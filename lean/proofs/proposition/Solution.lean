import Target
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecificLimits.Basic

private noncomputable def walkWeight {n k : ℕ} (G : SimpleGraph (Fin n)) (p : Fin (k + 1) → Fin n) : ENNReal :=
  ∏ i : Fin k, ((G.neighborSet (p i.castSucc)).ncard : ENNReal)⁻¹

private def isWalk {n k : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n) (p : Fin (k + 1) → Fin n) : Prop :=
  p 0 = x ∧ ∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ)

private lemma deg_pos_of_connected {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (hG : G.Connected) (v : Fin n) : 0 < (G.neighborSet v).ncard := by
  have hne : ∃ w : Fin n, w ≠ v := by
    by_cases h0 : v.val = 0
    · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
      have := congrArg Fin.val h; simp at this; omega
    · refine ⟨⟨0, by omega⟩, fun h => ?_⟩
      have := congrArg Fin.val h; simp at this; omega
  rcases hne with ⟨w, hne⟩
  obtain ⟨p⟩ := hG v w
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ u _ hadj _ =>
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, hadj⟩

private lemma deg_ne_zero_ennreal {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (hG : G.Connected) (v : Fin n) : ((G.neighborSet v).ncard : ENNReal) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.ne_of_gt (deg_pos_of_connected hn G hG v))

private lemma walkWeight_pos {n k : ℕ} (G : SimpleGraph (Fin n))
    (p : Fin (k + 1) → Fin n) : 0 < walkWeight G p := by
  unfold walkWeight
  rw [pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro i _
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

private lemma sum_neighbor_inv_eq_one {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (hG : G.Connected) (v : Fin n) [DecidableRel G.Adj] :
    ∑ u : Fin n, (if G.Adj v u then ((G.neighborSet v).ncard : ENNReal)⁻¹ else 0) = 1 := by
  have hsum : ∑ u : Fin n, (if G.Adj v u then ((G.neighborSet v).ncard : ENNReal)⁻¹ else 0) =
      ((Finset.univ.filter (fun u => G.Adj v u)).card : ENNReal) *
        ((G.neighborSet v).ncard : ENNReal)⁻¹ := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  have hcard : (Finset.univ.filter (fun u => G.Adj v u)).card = (G.neighborSet v).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext u
    simp [SimpleGraph.neighborSet]
  rw [hcard]
  exact ENNReal.mul_inv_cancel (deg_ne_zero_ennreal hn G hG v) (ENNReal.natCast_ne_top _)

open Classical in
private lemma sum_isWalk_weight {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (hG : G.Connected) (k : ℕ) (x : Fin n) :
    ∑ p : Fin (k + 1) → Fin n, (if isWalk G x p then walkWeight G p else 0) = 1 := by
  induction k generalizing x with
  | zero =>
    have huniq : ∀ p : Fin 1 → Fin n, isWalk G x p ↔ p = fun _ => x := by
      intro p
      constructor
      · intro hp; funext i
        have hi : i = 0 := Fin.ext (by omega)
        subst hi; exact hp.1
      · intro hp; subst hp; exact ⟨rfl, fun i => Fin.elim0 i⟩
    have hsum : ∑ p : Fin 1 → Fin n, (if isWalk G x p then walkWeight G p else 0) =
        walkWeight G (fun _ : Fin 1 => x) := by
      rw [Finset.sum_eq_single (fun _ : Fin 1 => x)]
      · simp [huniq]
      · intro p _ hne; simp [huniq, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]; simp [walkWeight]
  | succ k ih =>
    let e : (Fin (k + 2) → Fin n) ≃ (Fin n × (Fin (k + 1) → Fin n)) :=
      { toFun := fun p => (p 0, fun i => p i.succ)
        invFun := fun q => Fin.cons q.1 q.2
        left_inv := fun p => by
          funext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun q => by ext <;> simp }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · have hinner : ∀ q : Fin (k + 1) → Fin n,
          (if isWalk G x (Fin.cons x q) then walkWeight G (Fin.cons x q) else 0) =
          (if G.Adj x (q 0) then ((G.neighborSet x).ncard : ENNReal)⁻¹ else 0) *
            (if isWalk G (q 0) q then walkWeight G q else 0) := by
        intro q
        have his : isWalk G x (Fin.cons x q) ↔ G.Adj x (q 0) ∧ isWalk G (q 0) q := by
          constructor
          · intro ⟨_, hadj⟩
            refine ⟨by simpa using hadj 0, rfl, fun i => by simpa using hadj i.succ⟩
          · intro ⟨h0, _, hadj⟩
            refine ⟨rfl, fun i => Fin.cases (by simpa using h0) (fun j => by simpa using hadj j) i⟩
        by_cases h1 : G.Adj x (q 0)
        · by_cases h2 : isWalk G (q 0) q
          · have h3 : isWalk G x (Fin.cons x q) := his.mpr ⟨h1, h2⟩
            simp only [h1, h2, h3, ite_true]
            unfold walkWeight
            rw [Fin.prod_univ_succ]; simp
          · have h3 : ¬ isWalk G x (Fin.cons x q) := fun h => h2 (his.mp h).2
            simp [h1, h2, h3]
        · have h3 : ¬ isWalk G x (Fin.cons x q) := fun h => h1 (his.mp h).1
          simp [h1, h3]
      simp_rw [e, Equiv.coe_fn_symm_mk, hinner]
      have hpart : ∀ q : Fin (k + 1) → Fin n,
          (if G.Adj x (q 0) then ((G.neighborSet x).ncard : ENNReal)⁻¹ else 0) *
            (if isWalk G (q 0) q then walkWeight G q else 0) =
          ∑ u : Fin n, (if q 0 = u then
            (if G.Adj x u then ((G.neighborSet x).ncard : ENNReal)⁻¹ else 0) *
              (if isWalk G u q then walkWeight G q else 0) else 0) := by
        intro q
        rw [Finset.sum_eq_single (q 0)]
        · simp
        · intro u _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hpart]
      rw [Finset.sum_comm]
      have hstep : ∀ u : Fin n,
          ∑ q : Fin (k + 1) → Fin n, (if q 0 = u then
            (if G.Adj x u then ((G.neighborSet x).ncard : ENNReal)⁻¹ else 0) *
              (if isWalk G u q then walkWeight G q else 0) else 0) =
          (if G.Adj x u then ((G.neighborSet x).ncard : ENNReal)⁻¹ else 0) := by
        intro u
        have heq : ∀ q : Fin (k + 1) → Fin n,
            (if q 0 = u then
              (if G.Adj x u then ((G.neighborSet x).ncard : ENNReal)⁻¹ else 0) *
                (if isWalk G u q then walkWeight G q else 0) else 0) =
            (if G.Adj x u then ((G.neighborSet x).ncard : ENNReal)⁻¹ else 0) *
              (if isWalk G u q then walkWeight G q else 0) := by
          intro q
          by_cases hq : q 0 = u
          · simp [hq]
          · have hnw : ¬ isWalk G u q := fun h => hq h.1
            simp [hq, hnw]
        simp_rw [heq, ← Finset.mul_sum, ih u, mul_one]
      simp_rw [hstep]
      exact sum_neighbor_inv_eq_one hn G hG x
    · intro a _ hne
      apply Finset.sum_eq_zero
      intro q _
      have hnw : ¬ isWalk G x (Fin.cons a q) := fun h => hne h.1
      simp [e, hnw]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma weissLast_self {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) (x : Fin n) :
    weissLast G x x = 0 := by
  unfold weissLast
  have h0 : ∀ k : ℕ, (∑' p : {p : Fin (k + 1) → Fin n // weissTour G x x p},
      ∏ i : Fin k, ((G.neighborSet (p.val i.castSucc)).ncard : ENNReal)⁻¹) = 0 := by
    intro k
    have hempty : IsEmpty {p : Fin (k + 1) → Fin n // weissTour G x x p} := by
      refine ⟨fun ⟨p, hp⟩ => ?_⟩
      cases k with
      | zero =>
        have hne : ∃ z : Fin n, z ≠ x := by
          by_cases h0 : x.val = 0
          · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
            have := congrArg Fin.val h; simp at this; omega
          · refine ⟨⟨0, by omega⟩, fun h => ?_⟩
            have := congrArg Fin.val h; simp at this; omega
        rcases hne with ⟨z, hz⟩
        obtain ⟨i, _⟩ := hp.2.2.2.2 z hz
        exact Fin.elim0 i
      | succ k =>
        have h0 := hp.2.2.2.1 0
        simp [hp.1] at h0
    exact tsum_empty
  simp_rw [h0]
  exact tsum_zero

private lemma weissLast_congr_iso {n : ℕ} {G H : SimpleGraph (Fin n)} (e : G ≃g H)
    (x y : Fin n) : weissLast G x y = weissLast H (e x) (e y) := by
  unfold weissLast
  congr 1
  funext k
  let φ : {p : Fin (k + 1) → Fin n // weissTour G x y p} ≃
      {q : Fin (k + 1) → Fin n // weissTour H (e x) (e y) q} :=
    { toFun := fun ⟨p, hp⟩ =>
        ⟨fun i => e (p i), by
          refine ⟨by simp [hp.1], by simp [hp.2.1], ?_, ?_, ?_⟩
          · intro i; exact e.map_rel_iff.mpr (hp.2.2.1 i)
          · intro i h; exact hp.2.2.2.1 i (e.injective h)
          · intro z hz
            obtain ⟨i, hi⟩ := hp.2.2.2.2 (e.symm z) (fun h => hz (by rw [← h]; simp))
            exact ⟨i, by simp [hi]⟩⟩
      invFun := fun ⟨q, hq⟩ =>
        ⟨fun i => e.symm (q i), by
          refine ⟨by simp [hq.1], by simp [hq.2.1], ?_, ?_, ?_⟩
          · intro i; exact e.symm.map_rel_iff.mpr (hq.2.2.1 i)
          · intro i h
            apply hq.2.2.2.1 i
            have h' : e (e.symm (q i.castSucc)) = e y := congrArg e h
            simpa using h'
          · intro z hz
            obtain ⟨i, hi⟩ := hq.2.2.2.2 (e z) (fun h => hz (e.injective h))
            exact ⟨i, by simp [hi]⟩⟩
      left_inv := fun ⟨p, _⟩ => by ext i; simp
      right_inv := fun ⟨q, _⟩ => by ext i; simp }
  rw [← Equiv.tsum_eq φ]
  congr 1
  funext ⟨p, hp⟩
  congr 1
  funext i
  have hset : H.neighborSet (e (p i.castSucc)) = e '' G.neighborSet (p i.castSucc) := by
    ext w
    constructor
    · intro hw
      refine ⟨e.symm w, ?_, by simp⟩
      show G.Adj (p i.castSucc) (e.symm w)
      exact e.map_rel_iff.mp (by simpa using hw)
    · rintro ⟨u, hu, rfl⟩
      exact e.map_rel_iff.mpr hu
  have hcard : (H.neighborSet (e (p i.castSucc))).ncard = (G.neighborSet (p i.castSucc)).ncard := by
    rw [hset, Set.ncard_image_of_injective _ e.injective]
  show ((G.neighborSet (p i.castSucc)).ncard : ENNReal)⁻¹ =
    ((H.neighborSet (e (p i.castSucc))).ncard : ENNReal)⁻¹
  rw [hcard]

private def walkConcat {n a b : ℕ} (p : Fin (a + 1) → Fin n) (q : Fin (b + 1) → Fin n) :
    Fin (a + b + 1) → Fin n :=
  fun i => if h : i.val ≤ a then p ⟨i.val, by omega⟩ else q ⟨i.val - a, by omega⟩

private lemma walkConcat_left {n a b : ℕ} (p : Fin (a + 1) → Fin n) (q : Fin (b + 1) → Fin n)
    (i : Fin (a + 1)) : walkConcat p q ⟨i.val, by omega⟩ = p i := by
  simp [walkConcat, Nat.le_of_lt_succ i.isLt]

private lemma walkConcat_right {n a b : ℕ} (p : Fin (a + 1) → Fin n) (q : Fin (b + 1) → Fin n)
    (hpq : p (Fin.last a) = q 0) (j : Fin (b + 1)) :
    walkConcat p q ⟨a + j.val, by omega⟩ = q j := by
  unfold walkConcat
  by_cases h : a + j.val ≤ a
  · have hj0 : j.val = 0 := by omega
    have hj : j = 0 := Fin.ext hj0
    subst hj
    simpa [h, Fin.last] using hpq
  · simp [h]

private lemma walkConcat_isWalk {n a b : ℕ} {G : SimpleGraph (Fin n)} {x : Fin n}
    {p : Fin (a + 1) → Fin n} {q : Fin (b + 1) → Fin n}
    (hp : isWalk G x p) (hq : isWalk G (p (Fin.last a)) q) :
    isWalk G x (walkConcat p q) := by
  refine ⟨?_, ?_⟩
  · have := walkConcat_left p q 0
    simpa [hp.1] using this
  · intro i
    by_cases h : i.val < a
    · have h1 := walkConcat_left p q ⟨i.val, by omega⟩
      have h2 := walkConcat_left p q ⟨i.val + 1, by omega⟩
      have := hp.2 ⟨i.val, h⟩
      simpa [Fin.castSucc, Fin.succ] using h1.symm ▸ h2.symm ▸ this
    · have h1 := walkConcat_right p q hq.1.symm ⟨i.val - a, by omega⟩
      have h2 := walkConcat_right p q hq.1.symm ⟨i.val - a + 1, by omega⟩
      have hadj := hq.2 ⟨i.val - a, by omega⟩
      have heq1 : a + (i.val - a) = i.val := by omega
      have heq2 : a + (i.val - a + 1) = i.val + 1 := by omega
      have h1' : walkConcat p q i.castSucc = q ⟨i.val - a, by omega⟩ := by
        convert h1 using 2; exact Fin.ext heq1.symm
      have h2' : walkConcat p q i.succ = q ⟨i.val - a + 1, by omega⟩ := by
        convert h2 using 2; exact Fin.ext heq2.symm
      rw [h1', h2']
      exact hadj

private lemma walkConcat_weight {n a b : ℕ} {G : SimpleGraph (Fin n)}
    (p : Fin (a + 1) → Fin n) (q : Fin (b + 1) → Fin n) (hpq : p (Fin.last a) = q 0) :
    walkWeight G (walkConcat p q) = walkWeight G p * walkWeight G q := by
  unfold walkWeight
  let e : Fin (a + b) ≃ Fin a ⊕ Fin b := finSumFinEquiv.symm
  rw [← Equiv.prod_comp e.symm, Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    have h1 : walkConcat p q ⟨i.val, by omega⟩ = p i.castSucc := walkConcat_left p q i.castSucc
    have heq : ((@finSumFinEquiv a b) (Sum.inl i)).castSucc = ⟨i.val, by omega⟩ := by
      ext; simp [finSumFinEquiv]
    show ((G.neighborSet (walkConcat p q ((@finSumFinEquiv a b) (Sum.inl i)).castSucc)).ncard : ENNReal)⁻¹ =
      ((G.neighborSet (p i.castSucc)).ncard : ENNReal)⁻¹
    rw [heq, h1]
  · apply Finset.prod_congr rfl
    intro j _
    have h2 : walkConcat p q ⟨a + j.val, by omega⟩ = q j.castSucc := walkConcat_right p q hpq j.castSucc
    have heq : ((@finSumFinEquiv a b) (Sum.inr j)).castSucc = ⟨a + j.val, by omega⟩ := by
      ext; simp [finSumFinEquiv]
    show ((G.neighborSet (walkConcat p q ((@finSumFinEquiv a b) (Sum.inr j)).castSucc)).ncard : ENNReal)⁻¹ =
      ((G.neighborSet (q j.castSucc)).ncard : ENNReal)⁻¹
    rw [heq, h2]

open Classical in
private lemma sum_covering_walks_eq {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (hG : G.Connected) (x : Fin n) (N : ℕ) :
    ∑ p : Fin (N + 1) → Fin n,
      (if isWalk G x p ∧ ∀ z : Fin n, ∃ i : Fin (N + 1), p i = z then walkWeight G p else 0) =
    ∑ y : Fin n, ∑ k ∈ Finset.range (N + 1),
      ∑ p : Fin (k + 1) → Fin n, (if weissTour G x y p then walkWeight G p else 0) := by
  have hcov_uniq : ∀ p : Fin (N + 1) → Fin n,
      (isWalk G x p ∧ ∀ z : Fin n, ∃ i : Fin (N + 1), p i = z) →
      ∃! k : Fin (N + 1), weissTour G x (p k) (fun i : Fin (k.val + 1) => p ⟨i.val, by omega⟩) := by
    intro p ⟨hpw, hcov⟩
    let firstHit : Fin n → ℕ := fun z => Nat.find (show ∃ m : ℕ, ∃ h : m ≤ N, p ⟨m, by omega⟩ = z from
      let ⟨i, hi⟩ := hcov z; ⟨i.val, Nat.le_of_lt_succ i.isLt, hi⟩)
    have hfh_spec : ∀ z : Fin n, ∃ h : firstHit z ≤ N, p ⟨firstHit z, by omega⟩ = z :=
      fun z => Nat.find_spec (show ∃ m : ℕ, ∃ h : m ≤ N, p ⟨m, by omega⟩ = z from
        let ⟨i, hi⟩ := hcov z; ⟨i.val, Nat.le_of_lt_succ i.isLt, hi⟩)
    have hfh_min : ∀ z : Fin n, ∀ m : ℕ, ∀ hm : m ≤ N, p ⟨m, by omega⟩ = z → firstHit z ≤ m :=
      fun z m hm hpz => Nat.find_min' _ ⟨hm, hpz⟩
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨x, Finset.mem_univ _⟩
    obtain ⟨y, _, hy_max⟩ := Finset.exists_max_image Finset.univ firstHit hne
    obtain ⟨hy_le, hy_eq⟩ := hfh_spec y
    refine ⟨⟨firstHit y, by omega⟩, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa using hpw.1
      · simp [Fin.last]
      · intro i; exact hpw.2 ⟨i.val, by omega⟩
      · intro i hEq
        have hle := hfh_min y i.val (by omega) (by simpa [hy_eq] using hEq)
        have hi : i.val < firstHit y := i.isLt
        omega
      · intro z hz
        obtain ⟨hz_le, hz_eq⟩ := hfh_spec z
        have hle : firstHit z ≤ firstHit y := hy_max z (Finset.mem_univ z)
        have hlt : firstHit z < firstHit y := by
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact hlt
          · exfalso; apply hz
            rw [← hz_eq]
            exact congrArg p (Fin.ext heq)
        exact ⟨⟨firstHit z, hlt⟩, hz_eq⟩
    · intro k' hk'
      ext
      have h1 : firstHit (p k') ≤ k'.val := hfh_min (p k') k'.val (Nat.le_of_lt_succ k'.isLt) rfl
      have h2 : ∀ i : Fin k'.val, p ⟨i.val, by omega⟩ ≠ p k' := fun i => hk'.2.2.2.1 i
      have h3 : firstHit (p k') = k'.val := by
        by_contra hne'
        have hlt : firstHit (p k') < k'.val := by omega
        obtain ⟨_, heq⟩ := hfh_spec (p k')
        exact h2 ⟨firstHit (p k'), hlt⟩ heq
      have h4 : firstHit (p k') ≤ firstHit y := hy_max (p k') (Finset.mem_univ _)
      by_cases hyk : y = p k'
      · simp only [hyk, h3]
      · obtain ⟨i, hi⟩ := hk'.2.2.2.2 y hyk
        have h5 : firstHit y ≤ i.val := hfh_min y i.val (by omega) hi
        have hi_lt : i.val < k'.val := i.isLt
        omega
  have hlhs : ∑ p : Fin (N + 1) → Fin n,
      (if isWalk G x p ∧ ∀ z : Fin n, ∃ i : Fin (N + 1), p i = z then walkWeight G p else 0) =
    ∑ k : Fin (N + 1), ∑ y : Fin n, ∑ p : Fin (N + 1) → Fin n,
      (if isWalk G x p ∧ p k = y ∧
          weissTour G x y (fun i : Fin (k.val + 1) => p ⟨i.val, by omega⟩)
        then walkWeight G p else 0) := by
    conv_rhs =>
      enter [2, k]
      rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : isWalk G x p ∧ ∀ z : Fin n, ∃ i : Fin (N + 1), p i = z
    · simp only [hp, ite_true]
      obtain ⟨k0, hk0, huniq⟩ := hcov_uniq p hp
      rw [Finset.sum_eq_single k0]
      · rw [Finset.sum_eq_single (p k0)]
        · simp [hp.1, hk0]
        · intro y _ hy; simp [Ne.symm hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk
        apply Finset.sum_eq_zero
        intro y _
        rw [if_neg]
        rintro ⟨_, rfl, hwt⟩
        exact hk (huniq k hwt)
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hp, ite_false]
      symm
      apply Finset.sum_eq_zero
      intro k _
      apply Finset.sum_eq_zero
      intro y _
      rw [if_neg]
      rintro ⟨hw, hpk, hwt⟩
      apply hp
      refine ⟨hw, fun z => ?_⟩
      by_cases hzy : z = y
      · exact ⟨k, hpk.trans hzy.symm⟩
      · obtain ⟨i, hi⟩ := hwt.2.2.2.2 z hzy
        exact ⟨⟨i.val, by omega⟩, hi⟩
  rw [hlhs, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  have hrange : (∑ k : Fin (N + 1), ∑ p : Fin (N + 1) → Fin n,
      (if isWalk G x p ∧ p k = y ∧
          weissTour G x y (fun i : Fin (k.val + 1) => p ⟨i.val, by omega⟩)
        then walkWeight G p else 0)) =
    ∑ k ∈ Finset.range (N + 1), if hk : k < N + 1 then
      ∑ p : Fin (N + 1) → Fin n,
        (if isWalk G x p ∧ p ⟨k, hk⟩ = y ∧
            weissTour G x y (fun i : Fin (k + 1) => p ⟨i.val, by omega⟩)
          then walkWeight G p else 0) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k _
    simp [k.isLt]
  rw [hrange]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k < N + 1 := Finset.mem_range.mp hk
  simp only [hk', dite_true]
  have hsplit : k + (N - k) = N := by omega
  let eN : (Fin (N + 1) → Fin n) ≃ (Fin (k + (N - k) + 1) → Fin n) :=
    Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl _)
  have hsum_k : ∑ p : Fin (k + (N - k) + 1) → Fin n,
      (if isWalk G x p ∧ p ⟨k, by omega⟩ = y ∧
          weissTour G x y (fun i : Fin (k + 1) => p ⟨i.val, by omega⟩)
        then walkWeight G p else 0) =
      ∑ q : Fin (k + 1) → Fin n, (if weissTour G x y q then walkWeight G q else 0) := by
    let φ : (Fin (k + (N - k) + 1) → Fin n) ≃
        ((Fin (k + 1) → Fin n) × (Fin (N - k) → Fin n)) :=
      { toFun := fun p => (fun i => p ⟨i.val, by omega⟩, fun j => p ⟨k + 1 + j.val, by omega⟩)
        invFun := fun qr => fun i =>
          if h : i.val ≤ k then qr.1 ⟨i.val, by omega⟩ else qr.2 ⟨i.val - (k + 1), by omega⟩
        left_inv := fun p => by
          funext i
          by_cases h : i.val ≤ k
          · simp [h]
          · simp only [h, dite_false]; congr 1; apply Fin.ext; dsimp; omega
        right_inv := fun ⟨q, r⟩ => by
          ext i
          · simp [Nat.le_of_lt_succ i.isLt]
          · have h : ¬ (k + 1 + i.val ≤ k) := by omega
            simp [h] }
    rw [← Equiv.sum_comp φ.symm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro q _
    by_cases hq : weissTour G x y q
    · simp only [hq, ite_true]
      have hterm : ∀ r : Fin (N - k) → Fin n,
          (if isWalk G x (φ.symm (q, r)) ∧ (φ.symm (q, r)) ⟨k, by omega⟩ = y ∧
              weissTour G x y (fun i : Fin (k + 1) => (φ.symm (q, r)) ⟨i.val, by omega⟩)
            then walkWeight G (φ.symm (q, r)) else 0) =
          walkWeight G q * (if isWalk G y (Fin.cons y r) then walkWeight G (Fin.cons y r) else 0) := by
        intro r
        have hcat : φ.symm (q, r) = walkConcat q (Fin.cons y r) := by
          funext i
          unfold walkConcat
          simp only [φ, Equiv.coe_fn_symm_mk]
          by_cases h : i.val ≤ k
          · simp [h]
          · simp only [h, dite_false]
            have hsucc : (⟨i.val - k, by omega⟩ : Fin (N - k + 1)) =
                (⟨i.val - (k + 1), by omega⟩ : Fin (N - k)).succ := by
              ext; simp [Fin.succ]; omega
            rw [hsucc, Fin.cons_succ]
        rw [hcat]
        have hpref : (fun i : Fin (k + 1) => walkConcat q (Fin.cons y r) ⟨i.val, by omega⟩) = q := by
          funext i; exact walkConcat_left q (Fin.cons y r) i
        have hpk : walkConcat q (Fin.cons y r) ⟨k, by omega⟩ = y := by
          have h1 := walkConcat_left q (Fin.cons y r) (Fin.last k)
          exact h1.trans hq.2.1
        have hiff : isWalk G x (walkConcat q (Fin.cons y r)) ↔ isWalk G y (Fin.cons y r) := by
          constructor
          · intro hw
            refine ⟨by simp, fun j => ?_⟩
            have h1 := walkConcat_right q (Fin.cons y r) (by simpa using hq.2.1) j.castSucc
            have h2 := walkConcat_right q (Fin.cons y r) (by simpa using hq.2.1) j.succ
            have hadj := hw.2 ⟨k + j.val, by omega⟩
            have heq1 : (⟨k + j.val, by omega⟩ : Fin (k + (N - k))).castSucc =
                ⟨k + j.castSucc.val, by omega⟩ := by ext; simp
            have heq2 : (⟨k + j.val, by omega⟩ : Fin (k + (N - k))).succ =
                ⟨k + j.succ.val, by omega⟩ := by ext; simp; omega
            rw [heq1, h1, heq2, h2] at hadj
            exact hadj
          · intro hrw
            exact walkConcat_isWalk ⟨hq.1, hq.2.2.1⟩ (by simpa [hq.2.1] using hrw)
        rw [hpref, hpk]
        by_cases hrw : isWalk G y (Fin.cons y r)
        · have hcw : isWalk G x (walkConcat q (Fin.cons y r)) := hiff.mpr hrw
          simp only [hrw, hcw, hq, true_and, ite_true]
          exact walkConcat_weight q (Fin.cons y r) (by simpa using hq.2.1)
        · have hcw : ¬ isWalk G x (walkConcat q (Fin.cons y r)) := fun h => hrw (hiff.mp h)
          simp [hrw, hcw]
      simp_rw [hterm, ← Finset.mul_sum]
      have hsum_r : ∑ r : Fin (N - k) → Fin n,
          (if isWalk G y (Fin.cons y r) then walkWeight G (Fin.cons y r) else 0) = 1 := by
        have := sum_isWalk_weight hn G hG (N - k) y
        rw [← this]
        let e0 : (Fin (N - k + 1) → Fin n) ≃ (Fin n × (Fin (N - k) → Fin n)) :=
          { toFun := fun p => (p 0, fun j => p j.succ)
            invFun := fun p => Fin.cons p.1 p.2
            left_inv := fun p => by funext i; refine Fin.cases ?_ ?_ i <;> simp
            right_inv := fun p => by ext <;> simp }
        rw [← Equiv.sum_comp e0.symm, Fintype.sum_prod_type]
        symm
        rw [Finset.sum_eq_single y]
        · rfl
        · intro a _ ha
          apply Finset.sum_eq_zero
          intro r _
          have hnw : ¬ isWalk G y (Fin.cons a r) := fun h => ha h.1
          simp [e0, hnw]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum_r, mul_one]
    · simp only [hq, ite_false]
      apply Finset.sum_eq_zero
      intro r _
      have hpref : (fun i : Fin (k + 1) => (φ.symm (q, r)) ⟨i.val, by omega⟩) = q := by
        funext i; simp [φ, Nat.le_of_lt_succ i.isLt]
      rw [hpref]
      simp [hq]
  rw [← hsum_k, ← Equiv.sum_comp eN]
  apply Finset.sum_congr rfl
  intro p _
  have hval : ∀ i : Fin (N + 1), eN p ⟨i.val, by omega⟩ = p i := fun i => by
    simp [eN, finCongr]
  have hwalk : isWalk G x (eN p) ↔ isWalk G x p := by
    constructor
    · intro ⟨h0, ha⟩
      refine ⟨by simpa [eN, finCongr] using h0, fun i => ?_⟩
      have h1 := ha ⟨i.val, by omega⟩
      have hc1 : eN p (⟨i.val, by omega⟩ : Fin (k + (N - k))).castSucc = p i.castSucc := hval i.castSucc
      have hc2 : eN p (⟨i.val, by omega⟩ : Fin (k + (N - k))).succ = p i.succ := hval i.succ
      rwa [hc1, hc2] at h1
    · intro ⟨h0, ha⟩
      refine ⟨by simpa [eN, finCongr] using h0, fun i => ?_⟩
      have h1 := ha ⟨i.val, by omega⟩
      have hc1 : eN p i.castSucc = p (⟨i.val, by omega⟩ : Fin N).castSucc := hval (⟨i.val, by omega⟩ : Fin N).castSucc
      have hc2 : eN p i.succ = p (⟨i.val, by omega⟩ : Fin N).succ := hval (⟨i.val, by omega⟩ : Fin N).succ
      rwa [hc1, hc2]
  have hpk : eN p ⟨k, by omega⟩ = p ⟨k, hk'⟩ := hval ⟨k, hk'⟩
  have hpref : (fun i : Fin (k + 1) => eN p ⟨i.val, by omega⟩) =
      (fun i : Fin (k + 1) => p ⟨i.val, by omega⟩) := by
    funext i; exact hval ⟨i.val, by omega⟩
  have hwt : walkWeight G (eN p) = walkWeight G p := by
    unfold walkWeight
    rw [← Equiv.prod_comp (finCongr hsplit).symm]
    apply Finset.prod_congr rfl
    intro i _
    have h1 : eN p ((finCongr hsplit).symm i).castSucc = p i.castSucc := by
      simpa [eN, finCongr] using hval i.castSucc
    rw [h1]
  simp [hwalk, hpk, hpref, hwt]

private noncomputable def avoidWeight {n : ℕ} (G : SimpleGraph (Fin n)) (x z : Fin n) (k : ℕ) : ENNReal :=
  open Classical in
  ∑ p : Fin (k + 1) → Fin n,
    if isWalk G x p ∧ ∀ i : Fin (k + 1), p i ≠ z then walkWeight G p else 0

open Classical in
private lemma avoidWeight_one_block {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (hG : G.Connected) (x z : Fin n) :
    avoidWeight G x z n ≤ 1 - ((n : ENNReal) ^ n)⁻¹ := by
  obtain ⟨w_raw⟩ := hG x z
  let w := w_raw.toPath
  have hlen : w.1.length < n := by
    have hnd := w.2.support_nodup
    have hcard : w.1.support.length ≤ Fintype.card (Fin n) := List.Nodup.length_le_card hnd
    rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at hcard
    omega
  have hdeg : 0 < (G.neighborSet z).ncard := deg_pos_of_connected hn G hG z
  obtain ⟨z', hz'⟩ := (Set.ncard_pos (Set.toFinite _)).mp hdeg
  let p0 : Fin (n + 1) → Fin n := fun i =>
    if i.val ≤ w.1.length then w.1.getVert i.val
    else if (i.val - w.1.length) % 2 = 1 then z' else z
  have hp0_walk : isWalk G x p0 := by
    refine ⟨?_, ?_⟩
    · simp [p0]
    · intro i
      by_cases h1 : i.val < w.1.length
      · have h2 : i.val + 1 ≤ w.1.length := by omega
        have h3 : i.val ≤ w.1.length := by omega
        simp only [p0, Fin.val_castSucc, Fin.val_succ, h3, h2, ite_true]
        exact w.1.adj_getVert_succ h1
      · by_cases h2 : i.val = w.1.length
        · have h3 : ¬ (i.val + 1 ≤ w.1.length) := by omega
          have h4 : i.val ≤ w.1.length := by omega
          simp only [p0, Fin.val_castSucc, Fin.val_succ, h4, h3, ite_true, ite_false]
          simp only [h2, SimpleGraph.Walk.getVert_length]
          have hmod : (w.1.length + 1 - w.1.length) % 2 = 1 := by omega
          simp only [hmod, ite_true]
          exact hz'
        · have h3 : ¬ (i.val ≤ w.1.length) := by omega
          have h4 : ¬ (i.val + 1 ≤ w.1.length) := by omega
          simp only [p0, Fin.val_castSucc, Fin.val_succ, h3, h4, ite_false]
          by_cases hm : (i.val - w.1.length) % 2 = 1
          · have hm' : (i.val + 1 - w.1.length) % 2 ≠ 1 := by omega
            simp only [hm, hm', ite_true, ite_false]
            exact hz'.symm
          · have hm' : (i.val + 1 - w.1.length) % 2 = 1 := by omega
            simp only [hm, hm', ite_true, ite_false]
            exact hz'
  have hp0_hits : ∃ i : Fin (n + 1), p0 i = z := by
    refine ⟨⟨w.1.length, by omega⟩, ?_⟩
    simp [p0]
  have hp0_wt : ((n : ENNReal) ^ n)⁻¹ ≤ walkWeight G p0 := by
    unfold walkWeight
    have hprod : ((n : ENNReal) ^ n)⁻¹ = ∏ _i : Fin n, (n : ENNReal)⁻¹ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.inv_pow]
    rw [hprod]
    apply Finset.prod_le_prod'
    intro i _
    apply ENNReal.inv_le_inv.mpr
    have hcard_le : (G.neighborSet (p0 i.castSucc)).ncard ≤ n := by
      calc (G.neighborSet (p0 i.castSucc)).ncard
        ≤ (Set.univ : Set (Fin n)).ncard := Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
        _ = n := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact_mod_cast hcard_le
  have hsum_le : avoidWeight G x z n + walkWeight G p0 ≤ 1 := by
    rw [← sum_isWalk_weight hn G hG n x]
    unfold avoidWeight
    have hnot : ¬ (isWalk G x p0 ∧ ∀ i : Fin (n + 1), p0 i ≠ z) := by
      rintro ⟨_, hne⟩
      obtain ⟨i, hi⟩ := hp0_hits
      exact hne i hi
    calc (∑ p : Fin (n + 1) → Fin n,
          if isWalk G x p ∧ ∀ i : Fin (n + 1), p i ≠ z then walkWeight G p else 0) + walkWeight G p0
      = ∑ p : Fin (n + 1) → Fin n,
          ((if isWalk G x p ∧ ∀ i : Fin (n + 1), p i ≠ z then walkWeight G p else 0) +
           (if p = p0 then walkWeight G p else 0)) := by
          rw [Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single p0]
          · simp
          · intro p _ hp; simp [hp]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ ≤ ∑ p : Fin (n + 1) → Fin n, (if isWalk G x p then walkWeight G p else 0) := by
          apply Finset.sum_le_sum
          intro p _
          by_cases hpeq : p = p0
          · subst hpeq
            have hnot2 : ¬ ∀ i : Fin (n + 1), p0 i ≠ z := fun h => hnot ⟨hp0_walk, h⟩
            simp [hp0_walk, hnot2]
          · by_cases hcond : isWalk G x p ∧ ∀ i : Fin (n + 1), p i ≠ z
            · simp [hpeq, hcond, hcond.1]
            · simp [hpeq, hcond]
  have hle2 : avoidWeight G x z n + ((n : ENNReal) ^ n)⁻¹ ≤ 1 :=
    (add_le_add_right hp0_wt _).trans hsum_le
  have hne_top : ((n : ENNReal) ^ n)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega)))
  exact ENNReal.le_sub_of_add_le_right hne_top hle2

open Classical in
private lemma avoidWeight_add {n : ℕ} (G : SimpleGraph (Fin n)) (x z : Fin n) (a b : ℕ)
    (C : ENNReal) (hC : ∀ u : Fin n, avoidWeight G u z b ≤ C) :
    avoidWeight G x z (a + b) ≤ avoidWeight G x z a * C := by
  unfold avoidWeight
  let φ : (Fin (a + b + 1) → Fin n) ≃ ((Fin (a + 1) → Fin n) × (Fin b → Fin n)) :=
    { toFun := fun p => (fun i => p ⟨i.val, by omega⟩, fun j => p ⟨a + 1 + j.val, by omega⟩)
      invFun := fun qr => fun i =>
        if h : i.val ≤ a then qr.1 ⟨i.val, by omega⟩ else qr.2 ⟨i.val - (a + 1), by omega⟩
      left_inv := fun p => by
        funext i
        by_cases h : i.val ≤ a
        · simp [h]
        · simp only [h, dite_false]; congr 1; apply Fin.ext; dsimp; omega
      right_inv := fun ⟨q, r⟩ => by
        ext i
        · simp [Nat.le_of_lt_succ i.isLt]
        · have h : ¬ (a + 1 + i.val ≤ a) := by omega
          simp [h] }
  rw [← Equiv.sum_comp φ.symm, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro q _
  by_cases hq : isWalk G x q ∧ ∀ i : Fin (a + 1), q i ≠ z
  · rw [if_pos hq]
    have hle : ∑ r : Fin b → Fin n,
        (if isWalk G x (φ.symm (q, r)) ∧ ∀ i : Fin (a + b + 1), (φ.symm (q, r)) i ≠ z
          then walkWeight G (φ.symm (q, r)) else 0) ≤
        walkWeight G q * avoidWeight G (q (Fin.last a)) z b := by
      unfold avoidWeight
      let e0 : (Fin (b + 1) → Fin n) ≃ (Fin n × (Fin b → Fin n)) :=
        { toFun := fun p => (p 0, fun j => p j.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun p => by funext i; refine Fin.cases ?_ ?_ i <;> simp
          right_inv := fun p => by ext <;> simp }
      have hsub : ∑ r : Fin b → Fin n,
          (if isWalk G (q (Fin.last a)) (Fin.cons (q (Fin.last a)) r) ∧
              ∀ j : Fin (b + 1), (Fin.cons (q (Fin.last a)) r : Fin (b + 1) → Fin n) j ≠ z
            then walkWeight G (Fin.cons (q (Fin.last a)) r) else 0) =
          ∑ p : Fin (b + 1) → Fin n,
            (if isWalk G (q (Fin.last a)) p ∧ ∀ j : Fin (b + 1), p j ≠ z
              then walkWeight G p else 0) := by
        rw [← Equiv.sum_comp e0.symm, Fintype.sum_prod_type]
        symm
        rw [Finset.sum_eq_single (q (Fin.last a))]
        · apply Finset.sum_congr rfl; intro r _; rfl
        · intro u _ hu
          apply Finset.sum_eq_zero
          intro r _
          have hnw : ¬ isWalk G (q (Fin.last a)) (Fin.cons u r) := fun h => hu h.1
          simp [e0, hnw]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← hsub, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro r _
      have hcat : φ.symm (q, r) = walkConcat q (Fin.cons (q (Fin.last a)) r) := by
        funext i
        unfold walkConcat
        simp only [φ, Equiv.coe_fn_symm_mk]
        by_cases h : i.val ≤ a
        · simp [h]
        · simp only [h, dite_false]
          have hsucc : (⟨i.val - a, by omega⟩ : Fin (b + 1)) =
              (⟨i.val - (a + 1), by omega⟩ : Fin b).succ := by
            ext; simp [Fin.succ]; omega
          rw [hsucc, Fin.cons_succ]
      rw [hcat]
      by_cases hcond : isWalk G x (walkConcat q (Fin.cons (q (Fin.last a)) r)) ∧
          ∀ i : Fin (a + b + 1), walkConcat q (Fin.cons (q (Fin.last a)) r) i ≠ z
      · have hrw : isWalk G (q (Fin.last a)) (Fin.cons (q (Fin.last a)) r) := by
          refine ⟨by simp, fun j => ?_⟩
          have h1 := walkConcat_right q (Fin.cons (q (Fin.last a)) r) (by simp) j.castSucc
          have h2 := walkConcat_right q (Fin.cons (q (Fin.last a)) r) (by simp) j.succ
          have hadj := hcond.1.2 ⟨a + j.val, by omega⟩
          have heq1 : (⟨a + j.val, by omega⟩ : Fin (a + b)).castSucc =
              ⟨a + j.castSucc.val, by omega⟩ := by ext; simp
          have heq2 : (⟨a + j.val, by omega⟩ : Fin (a + b)).succ =
              ⟨a + j.succ.val, by omega⟩ := by ext; simp; omega
          rw [heq1, h1, heq2, h2] at hadj
          exact hadj
        have hrav : ∀ j : Fin (b + 1), (Fin.cons (q (Fin.last a)) r : Fin (b + 1) → Fin n) j ≠ z := by
          intro j
          have := hcond.2 ⟨a + j.val, by omega⟩
          rwa [walkConcat_right q (Fin.cons (q (Fin.last a)) r) (by simp) j] at this
        rw [if_pos hcond, if_pos ⟨hrw, hrav⟩]
        exact le_of_eq (walkConcat_weight q (Fin.cons (q (Fin.last a)) r) (by simp))
      · rw [if_neg hcond]; exact bot_le
    exact hle.trans (mul_le_mul_of_nonneg_left (hC (q (Fin.last a))) bot_le)
  · simp only [hq, ite_false, zero_mul]
    rw [Finset.sum_eq_zero]
    intro r _
    have hnot : ¬ (isWalk G x (φ.symm (q, r)) ∧ ∀ i : Fin (a + b + 1), (φ.symm (q, r)) i ≠ z) := by
      rintro ⟨hw, hav⟩
      apply hq
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simpa [φ] using hw.1
      · intro i
        have hadj := hw.2 ⟨i.val, by omega⟩
        have h1 : (φ.symm (q, r)) (⟨i.val, by omega⟩ : Fin (a + b)).castSucc = q i.castSucc := by
          have hle : i.val ≤ a := Nat.le_of_lt i.isLt
          simp only [φ, Equiv.coe_fn_symm_mk, Fin.val_castSucc, hle, dite_true]; rfl
        have h2 : (φ.symm (q, r)) (⟨i.val, by omega⟩ : Fin (a + b)).succ = q i.succ := by
          have hle : i.val + 1 ≤ a := Nat.succ_le_of_lt i.isLt
          simp only [φ, Equiv.coe_fn_symm_mk, Fin.val_succ, hle, dite_true]; rfl
        rwa [h1, h2] at hadj
      · intro i
        have := hav ⟨i.val, by omega⟩
        simpa [φ, Nat.le_of_lt_succ i.isLt] using this
    simp [hnot]

open Classical in
private lemma avoidWeight_pow_bound {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (hG : G.Connected) (z : Fin n) (m : ℕ) :
    ∀ x : Fin n, avoidWeight G x z (m * n) ≤ (1 - ((n : ENNReal) ^ n)⁻¹) ^ m := by
  induction m with
  | zero =>
    intro x
    simp only [Nat.zero_mul, pow_zero]
    unfold avoidWeight
    calc ∑ p : Fin 1 → Fin n,
          (if isWalk G x p ∧ ∀ i : Fin 1, p i ≠ z then walkWeight G p else 0)
      ≤ ∑ p : Fin 1 → Fin n, (if isWalk G x p then walkWeight G p else 0) := by
          apply Finset.sum_le_sum
          intro p _
          by_cases h : isWalk G x p ∧ ∀ i : Fin 1, p i ≠ z
          · rw [if_pos h, if_pos h.1]
          · rw [if_neg h]; exact bot_le
      _ = 1 := sum_isWalk_weight hn G hG 0 x
  | succ m ih =>
    intro x
    have hmul : (m + 1) * n = n + m * n := by ring
    rw [hmul, pow_succ']
    calc avoidWeight G x z (n + m * n)
      ≤ avoidWeight G x z n * (1 - ((n : ENNReal) ^ n)⁻¹) ^ m :=
          avoidWeight_add G x z n (m * n) _ ih
      _ ≤ (1 - ((n : ENNReal) ^ n)⁻¹) * (1 - ((n : ENNReal) ^ n)⁻¹) ^ m :=
          mul_le_mul_of_nonneg_right (avoidWeight_one_block hn G hG x z) bot_le

open Classical in
private lemma weissLast_sum_eq_one {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (hG : G.Connected) (x : Fin n) :
    ∑ y : Fin n, weissLast G x y = 1 := by
  have hfin : ∀ y : Fin n, ∀ k : ℕ,
      (∑' p : {p : Fin (k + 1) → Fin n // weissTour G x y p},
        ∏ i : Fin k, ((G.neighborSet (p.val i.castSucc)).ncard : ENNReal)⁻¹) =
      ∑ p : Fin (k + 1) → Fin n, (if weissTour G x y p then walkWeight G p else 0) := by
    intro y k
    rw [tsum_fintype]
    have hsub : (∑ p : {p : Fin (k + 1) → Fin n // weissTour G x y p}, walkWeight G p.val) =
        ∑ p ∈ Finset.univ.filter (weissTour G x y), walkWeight G p :=
      (Finset.sum_subtype (Finset.univ.filter (weissTour G x y)) (by simp) (fun p => walkWeight G p)).symm
    change (∑ p : {p : Fin (k + 1) → Fin n // weissTour G x y p}, walkWeight G p.val) = _
    rw [hsub, Finset.sum_filter]
  have htsum_eq : ∀ y : Fin n, weissLast G x y =
      ⨆ N : ℕ, ∑ k ∈ Finset.range (N + 1),
        ∑ p : Fin (k + 1) → Fin n, (if weissTour G x y p then walkWeight G p else 0) := by
    intro y
    unfold weissLast
    simp_rw [hfin y]
    rw [ENNReal.tsum_eq_iSup_nat]
    apply le_antisymm
    · refine iSup_le fun N => ?_
      exact le_iSup_of_le N (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ N)))
    · refine iSup_le fun N => ?_
      exact le_iSup_of_le (N + 1) le_rfl
  apply le_antisymm
  · have hswap : ∑ y : Fin n, weissLast G x y =
        ∑' k : ℕ, ∑ y : Fin n,
          ∑ p : Fin (k + 1) → Fin n, (if weissTour G x y p then walkWeight G p else 0) := by
      unfold weissLast
      simp_rw [hfin]
      trans (∑' y : Fin n, ∑' k : ℕ, ∑ p : Fin (k + 1) → Fin n, if weissTour G x y p then walkWeight G p else 0)
      · exact (tsum_fintype _).symm
      · rw [ENNReal.tsum_comm]
        congr 1; funext k; exact tsum_fintype _
    rw [hswap, ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun M => ?_
    cases M with
    | zero => simp
    | succ N =>
      rw [Finset.sum_comm, ← sum_covering_walks_eq hn G hG x N, ← sum_isWalk_weight hn G hG N x]
      apply Finset.sum_le_sum
      intro p _
      by_cases h : isWalk G x p ∧ ∀ z : Fin n, ∃ i : Fin (N + 1), p i = z
      · simp [h, h.1]
      · simp [h]
  · have hbound : ∀ m : ℕ,
        1 ≤ (∑ y : Fin n, weissLast G x y) + (n : ENNReal) * (1 - ((n : ENNReal) ^ n)⁻¹) ^ m := by
      intro m
      let N := m * n
      have h1 : (1 : ENNReal) =
          (∑ p : Fin (N + 1) → Fin n,
            if isWalk G x p ∧ ∀ z : Fin n, ∃ i : Fin (N + 1), p i = z then walkWeight G p else 0) +
          (∑ p : Fin (N + 1) → Fin n,
            if isWalk G x p ∧ ¬ ∀ z : Fin n, ∃ i : Fin (N + 1), p i = z then walkWeight G p else 0) := by
        rw [← Finset.sum_add_distrib, ← sum_isWalk_weight hn G hG N x]
        apply Finset.sum_congr rfl
        intro p _
        by_cases hw : isWalk G x p
        · by_cases hc : ∀ z : Fin n, ∃ i : Fin (N + 1), p i = z
          · simp [hw, hc]
          · simp [hw, hc]
        · simp [hw]
      calc (1 : ENNReal)
        = (∑ p : Fin (N + 1) → Fin n,
            if isWalk G x p ∧ ∀ z : Fin n, ∃ i : Fin (N + 1), p i = z then walkWeight G p else 0) +
          (∑ p : Fin (N + 1) → Fin n,
            if isWalk G x p ∧ ¬ ∀ z : Fin n, ∃ i : Fin (N + 1), p i = z then walkWeight G p else 0) := h1
        _ ≤ (∑ y : Fin n, weissLast G x y) + (n : ENNReal) * (1 - ((n : ENNReal) ^ n)⁻¹) ^ m := by
            apply add_le_add
            · rw [sum_covering_walks_eq hn G hG x N]
              apply Finset.sum_le_sum
              intro y _
              rw [htsum_eq y]
              exact le_iSup (fun M => ∑ k ∈ Finset.range (M + 1),
                ∑ p : Fin (k + 1) → Fin n, if weissTour G x y p then walkWeight G p else 0) N
            · calc (∑ p : Fin (N + 1) → Fin n,
                    if isWalk G x p ∧ ¬ ∀ z : Fin n, ∃ i : Fin (N + 1), p i = z then walkWeight G p else 0)
                ≤ ∑ p : Fin (N + 1) → Fin n, ∑ z : Fin n,
                    if isWalk G x p ∧ ∀ i : Fin (N + 1), p i ≠ z then walkWeight G p else 0 := by
                    apply Finset.sum_le_sum
                    intro p _
                    by_cases hcond : isWalk G x p ∧ ¬ ∀ z : Fin n, ∃ i : Fin (N + 1), p i = z
                    · rw [if_pos hcond]
                      have hmiss : ∃ z : Fin n, ∀ i : Fin (N + 1), p i ≠ z := by
                        push_neg at hcond; exact hcond.2
                      obtain ⟨z0, hz0⟩ := hmiss
                      calc walkWeight G p
                        = (if isWalk G x p ∧ ∀ i : Fin (N + 1), p i ≠ z0 then walkWeight G p else 0) := by
                            simp [hcond.1, hz0]
                        _ ≤ ∑ z : Fin n, if isWalk G x p ∧ ∀ i : Fin (N + 1), p i ≠ z then walkWeight G p else 0 :=
                            Finset.single_le_sum (f := fun z : Fin n => if isWalk G x p ∧ ∀ i : Fin (N + 1), p i ≠ z then walkWeight G p else 0) (fun _ _ => bot_le) (Finset.mem_univ z0)
                    · rw [if_neg hcond]; exact bot_le
                _ = ∑ z : Fin n, avoidWeight G x z N := by
                    rw [Finset.sum_comm]; rfl
                _ ≤ ∑ _z : Fin n, (1 - ((n : ENNReal) ^ n)⁻¹) ^ m := by
                    apply Finset.sum_le_sum
                    intro z _
                    exact avoidWeight_pow_bound hn G hG z m x
                _ = (n : ENNReal) * (1 - ((n : ENNReal) ^ n)⁻¹) ^ m := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hlt1 : 1 - ((n : ENNReal) ^ n)⁻¹ < 1 := by
      have hpos : (0 : ENNReal) < ((n : ENNReal) ^ n)⁻¹ := by
        rw [pos_iff_ne_zero]
        exact ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (ENNReal.natCast_ne_top n))
      exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ne_of_gt hpos)
    have htend : Filter.Tendsto (fun m : ℕ => (∑ y : Fin n, weissLast G x y) +
        (n : ENNReal) * (1 - ((n : ENNReal) ^ n)⁻¹) ^ m) Filter.atTop
        (nhds ((∑ y : Fin n, weissLast G x y) + 0)) := by
      apply Filter.Tendsto.const_add
      have h0 : Filter.Tendsto (fun m : ℕ => (1 - ((n : ENNReal) ^ n)⁻¹) ^ m) Filter.atTop (nhds 0) :=
        ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt1
      simpa using ENNReal.Tendsto.const_mul h0 (Or.inr (ENNReal.natCast_ne_top n))
    rw [add_zero] at htend
    exact ge_of_tendsto htend (Filter.Eventually.of_forall hbound)

private lemma weissComplete_uniform {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (hG : G.Connected) (hcomp : weissComplete G) :
    ∀ x y : Fin n, weissLast G x y = if x = y then 0 else 1 / ((n - 1 : ℕ) : ENNReal) := by
  intro x y
  by_cases hxy : x = y
  · subst hxy; simp [weissLast_self hn G x]
  · simp only [hxy, ite_false]
    have heq : ∀ z : Fin n, z ≠ x → weissLast G x z = weissLast G x y := by
      intro z hz
      let e : G ≃g G :=
        { toEquiv := Equiv.swap z y
          map_rel_iff' := by
            intro a b
            constructor <;> intro hab
            · exact hcomp _ _ (fun h => G.ne_of_adj hab (by rw [h]))
            · exact hcomp _ _ (fun h => G.ne_of_adj hab ((Equiv.swap z y).injective h)) }
      have h1 := weissLast_congr_iso e x z
      have hx : e x = x := Equiv.swap_apply_of_ne_of_ne (Ne.symm hz) hxy
      have hz' : e z = y := Equiv.swap_apply_left z y
      rw [hx, hz'] at h1
      exact h1
    have hsum := weissLast_sum_eq_one hn G hG x
    have hsum2 : ∑ z : Fin n, weissLast G x z = ((n - 1 : ℕ) : ENNReal) * weissLast G x y := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), weissLast_self hn G x, zero_add]
      have hcongr : ∑ z ∈ Finset.univ.erase x, weissLast G x z =
          ∑ _z ∈ Finset.univ.erase x, weissLast G x y := by
        apply Finset.sum_congr rfl
        intro z hz
        exact heq z (Finset.ne_of_mem_erase hz)
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum2] at hsum
    have hne0 : ((n - 1 : ℕ) : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hneTop : ((n - 1 : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    calc weissLast G x y
      = ((n - 1 : ℕ) : ENNReal)⁻¹ * (((n - 1 : ℕ) : ENNReal) * weissLast G x y) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hneTop, one_mul]
      _ = ((n - 1 : ℕ) : ENNReal)⁻¹ * 1 := by rw [hsum]
      _ = 1 / ((n - 1 : ℕ) : ENNReal) := by rw [mul_one, one_div]

private def semiTour {n m : ℕ} (G : SimpleGraph (Fin n)) (u x y : Fin n)
    (q : Fin (m + 1) → Fin n) : Prop :=
  q 0 = u ∧ q (Fin.last m) = y ∧
  (∀ i : Fin m, G.Adj (q i.castSucc) (q i.succ)) ∧
  (∀ i : Fin m, q i.castSucc ≠ y) ∧
  (∀ z : Fin n, z ≠ x → z ≠ y → ∃ i : Fin m, q i.castSucc = z)

open Classical in
private lemma nonadj_pair_disconnects {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n))
    (hG : G.Connected)
    (hunif : ∀ x y : Fin n, weissLast G x y = if x = y then 0 else 1 / ((n - 1 : ℕ) : ENNReal))
    (x y : Fin n) (hxy : x ≠ y) (hnadj : ¬ G.Adj x y) :
    ¬ (G.induce {v : Fin n | v ≠ x ∧ v ≠ y}).Connected := by
  intro hconn
  have hn2 : 2 ≤ n := by omega
  have hdegx : 0 < (G.neighborSet x).ncard := deg_pos_of_connected hn2 G hG x
  have hdegy : 0 < (G.neighborSet y).ncard := deg_pos_of_connected hn2 G hG y
  obtain ⟨u0, hu0⟩ := (Set.ncard_pos (Set.toFinite _)).mp hdegx
  obtain ⟨w0, hw0⟩ := (Set.ncard_pos (Set.toFinite _)).mp hdegy
  have hu0_mem : u0 ∈ {v : Fin n | v ≠ x ∧ v ≠ y} :=
    ⟨(G.ne_of_adj hu0).symm, fun h => hnadj (h ▸ hu0)⟩
  have hw0_mem : w0 ∈ {v : Fin n | v ≠ x ∧ v ≠ y} :=
    ⟨fun h => hnadj ((h ▸ hw0).symm), (G.ne_of_adj hw0).symm⟩
  let S : Set (Fin n) := {v : Fin n | v ≠ x ∧ v ≠ y}
  let H := G.induce S
  have hex_walk : ∃ m : ℕ, ∃ q : Fin (m + 1) → Fin n,
      semiTour G u0 x y q ∧ ∀ i : Fin m, q i.castSucc ≠ x := by
    have hcover : ∀ L : List {v : Fin n // v ∈ S},
        ∃ a : {v : Fin n // v ∈ S}, ∃ p : H.Walk ⟨u0, hu0_mem⟩ a,
          ∀ z ∈ L, z ∈ p.support := by
      intro L
      induction L with
      | nil => exact ⟨⟨u0, hu0_mem⟩, SimpleGraph.Walk.nil, by simp⟩
      | cons z zs ih =>
        rcases ih with ⟨a, p, hp⟩
        obtain ⟨r⟩ := hconn a z
        refine ⟨z, p.append r, fun v hv => ?_⟩
        rcases List.mem_cons.mp hv with rfl | hzs
        · exact SimpleGraph.Walk.end_mem_support _
        · rw [SimpleGraph.Walk.support_append]; exact List.mem_append_left _ (hp v hzs)
    obtain ⟨a, p1, hp1⟩ := hcover (Finset.univ.toList)
    obtain ⟨p2⟩ := hconn a ⟨w0, hw0_mem⟩
    let p := p1.append p2
    refine ⟨p.length + 1, fun i => if h : i.val ≤ p.length then (p.getVert i.val).val else y, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [p]
      · have hnot : ¬ (p.length + 1 ≤ p.length) := by omega
        simp [Fin.last, hnot]
      · intro i
        by_cases h : i.val < p.length
        · have h1 : i.val ≤ p.length := by omega
          have h2 : i.val + 1 ≤ p.length := by omega
          simp only [Fin.val_castSucc, Fin.val_succ, h1, h2, dite_true]
          exact p.adj_getVert_succ h
        · have hi : i.val = p.length := by omega
          simp only [Fin.val_castSucc, Fin.val_succ, hi, le_rfl, dite_true,
            show ¬ (p.length + 1 ≤ p.length) by omega, dite_false, SimpleGraph.Walk.getVert_length]
          exact hw0.symm
      · intro i
        have h1 : i.val ≤ p.length := by omega
        simp only [Fin.val_castSucc, h1, dite_true]
        exact (p.getVert i.val).2.2
      · intro z hzx hzy
        have hzmem : (⟨z, ⟨hzx, hzy⟩⟩ : {v : Fin n // v ∈ S}) ∈ p.support := by
          rw [SimpleGraph.Walk.support_append]
          exact List.mem_append_left _ (hp1 ⟨z, ⟨hzx, hzy⟩⟩ (Finset.mem_toList.mpr (Finset.mem_univ _)))
        rw [SimpleGraph.Walk.mem_support_iff_exists_getVert] at hzmem
        rcases hzmem with ⟨j, hj_eq, hj_le⟩
        refine ⟨⟨j, by omega⟩, ?_⟩
        simp only [Fin.val_castSucc, hj_le, dite_true]
        exact congrArg Subtype.val hj_eq
    · intro i
      have h1 : i.val ≤ p.length := by omega
      simp only [Fin.val_castSucc, h1, dite_true]
      exact (p.getVert i.val).2.1
  rcases hex_walk with ⟨m0, q0, hq0_semi, hq0_nox⟩
  have hsemi_le : ∀ u : Fin n, G.Adj x u →
      weissLast G u y ≤ ∑' m : ℕ, ∑ q : Fin (m + 1) → Fin n,
        if semiTour G u x y q then walkWeight G q else 0 := by
    intro u _
    unfold weissLast
    apply ENNReal.tsum_le_tsum
    intro m
    rw [tsum_fintype]
    have hsub : (∑ p : {p : Fin (m + 1) → Fin n // weissTour G u y p},
        ∏ i : Fin m, ((G.neighborSet (p.val i.castSucc)).ncard : ENNReal)⁻¹) =
        ∑ q : Fin (m + 1) → Fin n, if weissTour G u y q then walkWeight G q else 0 := by
      change (∑ p : {p : Fin (m + 1) → Fin n // weissTour G u y p}, walkWeight G p.val) = _
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype (Finset.univ.filter (weissTour G u y)) (by simp) (fun q => walkWeight G q)).symm
    rw [hsub]
    apply Finset.sum_le_sum
    intro q _
    by_cases hq : weissTour G u y q
    · have hs : semiTour G u x y q :=
        ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, fun z _ hzy => hq.2.2.2.2 z hzy⟩
      rw [if_pos hq, if_pos hs]
    · rw [if_neg hq]; exact bot_le
  have hsemi_u0 : weissLast G u0 y + walkWeight G q0 ≤
      ∑' m : ℕ, ∑ q : Fin (m + 1) → Fin n,
        if semiTour G u0 x y q then walkWeight G q else 0 := by
    have hterm : ∀ m : ℕ,
        (∑ q : Fin (m + 1) → Fin n, if weissTour G u0 y q then walkWeight G q else 0) +
        (if m = m0 then walkWeight G q0 else 0) ≤
        ∑ q : Fin (m + 1) → Fin n, if semiTour G u0 x y q then walkWeight G q else 0 := by
      intro m
      by_cases hm : m = m0
      · subst m
        rw [if_pos rfl]
        have hnot_tour : ¬ weissTour G u0 y q0 := by
          intro ht
          obtain ⟨i, hi⟩ := ht.2.2.2.2 x hxy
          exact hq0_nox i hi
        calc (∑ q : Fin (m0 + 1) → Fin n, if weissTour G u0 y q then walkWeight G q else 0) + walkWeight G q0
          = ∑ q : Fin (m0 + 1) → Fin n,
              ((if weissTour G u0 y q then walkWeight G q else 0) +
               (if q = q0 then walkWeight G q else 0)) := by
              rw [Finset.sum_add_distrib]
              congr 1
              rw [Finset.sum_eq_single q0]
              · simp
              · intro q _ hq; simp [hq]
              · intro h; exact absurd (Finset.mem_univ _) h
          _ ≤ ∑ q : Fin (m0 + 1) → Fin n, if semiTour G u0 x y q then walkWeight G q else 0 := by
              apply Finset.sum_le_sum
              intro q _
              by_cases hqq0 : q = q0
              · subst hqq0
                rw [if_neg hnot_tour, if_pos rfl, zero_add, if_pos hq0_semi]
              · rw [if_neg hqq0, add_zero]
                by_cases hqt : weissTour G u0 y q
                · have hs : semiTour G u0 x y q :=
                    ⟨hqt.1, hqt.2.1, hqt.2.2.1, hqt.2.2.2.1, fun z _ hzy => hqt.2.2.2.2 z hzy⟩
                  rw [if_pos hqt, if_pos hs]
                · rw [if_neg hqt]; exact bot_le
      · rw [if_neg hm, add_zero]
        apply Finset.sum_le_sum
        intro q _
        by_cases hqt : weissTour G u0 y q
        · have hs : semiTour G u0 x y q :=
            ⟨hqt.1, hqt.2.1, hqt.2.2.1, hqt.2.2.2.1, fun z _ hzy => hqt.2.2.2.2 z hzy⟩
          rw [if_pos hqt, if_pos hs]
        · rw [if_neg hqt]; exact bot_le
    have hsum_add : (∑' m : ℕ, ∑ q : Fin (m + 1) → Fin n,
          if weissTour G u0 y q then walkWeight G q else 0) +
        (∑' m : ℕ, if m = m0 then walkWeight G q0 else 0) ≤
        ∑' m : ℕ, ∑ q : Fin (m + 1) → Fin n,
          if semiTour G u0 x y q then walkWeight G q else 0 := by
      rw [← ENNReal.tsum_add]
      exact ENNReal.tsum_le_tsum hterm
    have hw_eq : weissLast G u0 y = ∑' m : ℕ, ∑ q : Fin (m + 1) → Fin n,
        if weissTour G u0 y q then walkWeight G q else 0 := by
      unfold weissLast
      congr 1; funext m
      rw [tsum_fintype]
      change (∑ p : {p : Fin (m + 1) → Fin n // weissTour G u0 y p}, walkWeight G p.val) = _
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype (Finset.univ.filter (weissTour G u0 y)) (by simp) (fun q => walkWeight G q)).symm
    have hite_m0 : (∑' m : ℕ, if m = m0 then walkWeight G q0 else 0) = walkWeight G q0 := by
      simpa using (tsum_ite_eq m0 (fun _ => walkWeight G q0))
    rw [hw_eq, ← hite_m0]
    exact hsum_add
  have hfirst_step : ((G.neighborSet x).ncard : ENNReal)⁻¹ *
      ∑ u : Fin n, (if G.Adj x u then
        ∑' m : ℕ, ∑ q : Fin (m + 1) → Fin n,
          if semiTour G u x y q then walkWeight G q else 0 else 0) ≤
      weissLast G x y := by
    have hstep_m : ∀ m : ℕ,
        ((G.neighborSet x).ncard : ENNReal)⁻¹ *
        ∑ u : Fin n, (if G.Adj x u then
          ∑ q : Fin (m + 1) → Fin n, if semiTour G u x y q then walkWeight G q else 0 else 0) ≤
        ∑ p : Fin (m + 2) → Fin n, if weissTour G x y p then walkWeight G p else 0 := by
      intro m
      let e : (Fin (m + 2) → Fin n) ≃ (Fin n × (Fin (m + 1) → Fin n)) :=
        { toFun := fun p => (p 0, fun i => p i.succ)
          invFun := fun pq => Fin.cons pq.1 pq.2
          left_inv := fun p => by funext i; refine Fin.cases ?_ ?_ i <;> simp
          right_inv := fun pq => by ext <;> simp }
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      have hle_x : (∑ q : Fin (m + 1) → Fin n,
          if weissTour G x y (Fin.cons x q) then walkWeight G (Fin.cons x q) else 0) ≤
          ∑ a : Fin n, ∑ q : Fin (m + 1) → Fin n,
            if weissTour G x y (e.symm (a, q)) then walkWeight G (e.symm (a, q)) else 0 :=
        Finset.single_le_sum (f := fun a : Fin n => ∑ q : Fin (m + 1) → Fin n,
          if weissTour G x y (e.symm (a, q)) then walkWeight G (e.symm (a, q)) else 0)
          (fun _ _ => bot_le) (Finset.mem_univ x)
      refine le_trans ?_ hle_x
      rw [Finset.mul_sum]
      have hpart : ∀ q : Fin (m + 1) → Fin n,
          (∑ u : Fin n, if q 0 = u ∧ G.Adj x u ∧ semiTour G u x y q
            then ((G.neighborSet x).ncard : ENNReal)⁻¹ * walkWeight G q else 0) ≤
          if weissTour G x y (Fin.cons x q) then walkWeight G (Fin.cons x q) else 0 := by
        intro q
        rw [Finset.sum_eq_single (q 0)]
        · by_cases hcond : q 0 = q 0 ∧ G.Adj x (q 0) ∧ semiTour G (q 0) x y q
          · rw [if_pos hcond]
            have hwt : weissTour G x y (Fin.cons x q) := by
              rcases hcond with ⟨_, hadj, hq0, hql, hqa, hqny, hqcov⟩
              refine ⟨by simp, by rw [← Fin.succ_last]; simpa using hql, ?_, ?_, ?_⟩
              · intro i
                refine Fin.cases ?_ ?_ i
                · simpa [hq0] using hadj
                · intro j; simpa using hqa j
              · intro i
                refine Fin.cases ?_ ?_ i
                · simpa using hxy
                · intro j; simpa using hqny j
              · intro z hzy
                by_cases hzx : z = x
                · exact ⟨0, by simp [hzx]⟩
                · obtain ⟨j, hj⟩ := hqcov z hzx hzy
                  exact ⟨j.succ, by simpa using hj⟩
            rw [if_pos hwt]
            unfold walkWeight
            rw [Fin.prod_univ_succ]; simp
          · rw [if_neg hcond]; exact bot_le
        · intro u _ hu; rw [if_neg (fun h => hu h.1.symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      calc ∑ u : Fin n, ((G.neighborSet x).ncard : ENNReal)⁻¹ *
            (if G.Adj x u then ∑ q : Fin (m + 1) → Fin n,
              if semiTour G u x y q then walkWeight G q else 0 else 0)
        = ∑ u : Fin n, ∑ q : Fin (m + 1) → Fin n,
            if q 0 = u ∧ G.Adj x u ∧ semiTour G u x y q
              then ((G.neighborSet x).ncard : ENNReal)⁻¹ * walkWeight G q else 0 := by
            apply Finset.sum_congr rfl
            intro u _
            by_cases hu : G.Adj x u
            · rw [if_pos hu, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro q _
              by_cases hs : semiTour G u x y q
              · rw [if_pos hs, if_pos ⟨hs.1, hu, hs⟩]
              · rw [if_neg hs, mul_zero, if_neg (fun h => hs h.2.2)]
            · rw [if_neg hu, mul_zero]
              symm; apply Finset.sum_eq_zero; intro q _
              rw [if_neg (fun h => hu h.2.1)]
        _ = ∑ q : Fin (m + 1) → Fin n, ∑ u : Fin n,
            if q 0 = u ∧ G.Adj x u ∧ semiTour G u x y q
              then ((G.neighborSet x).ncard : ENNReal)⁻¹ * walkWeight G q else 0 :=
            Finset.sum_comm
        _ ≤ ∑ q : Fin (m + 1) → Fin n,
            if weissTour G x y (Fin.cons x q) then walkWeight G (Fin.cons x q) else 0 :=
            Finset.sum_le_sum (fun q _ => hpart q)
    have hswap : ((G.neighborSet x).ncard : ENNReal)⁻¹ *
        ∑ u : Fin n, (if G.Adj x u then
          ∑' m : ℕ, ∑ q : Fin (m + 1) → Fin n,
            if semiTour G u x y q then walkWeight G q else 0 else 0) =
        ∑' m : ℕ, ((G.neighborSet x).ncard : ENNReal)⁻¹ *
          ∑ u : Fin n, (if G.Adj x u then
            ∑ q : Fin (m + 1) → Fin n,
              if semiTour G u x y q then walkWeight G q else 0 else 0) := by
      rw [ENNReal.tsum_mul_left]
      congr 1
      have hite : ∀ u : Fin n,
          (if G.Adj x u then ∑' m : ℕ, ∑ q : Fin (m + 1) → Fin n,
              if semiTour G u x y q then walkWeight G q else 0 else 0) =
          ∑' m : ℕ, if G.Adj x u then ∑ q : Fin (m + 1) → Fin n,
              if semiTour G u x y q then walkWeight G q else 0 else 0 := by
        intro u; by_cases hu : G.Adj x u <;> simp [hu]
      simp_rw [hite]
      trans (∑' u : Fin n, ∑' m : ℕ, if G.Adj x u then ∑ q : Fin (m + 1) → Fin n,
          if semiTour G u x y q then walkWeight G q else 0 else 0)
      · exact (tsum_fintype _).symm
      · rw [ENNReal.tsum_comm]
        congr 1; funext m; exact tsum_fintype _
    rw [hswap]
    have hw_shift : (∑' m : ℕ, ∑ p : Fin (m + 2) → Fin n,
        if weissTour G x y p then walkWeight G p else 0) ≤ weissLast G x y := by
      unfold weissLast
      have hfin : ∀ k : ℕ,
          (∑' p : {p : Fin (k + 1) → Fin n // weissTour G x y p},
            ∏ i : Fin k, ((G.neighborSet (p.val i.castSucc)).ncard : ENNReal)⁻¹) =
          ∑ p : Fin (k + 1) → Fin n, if weissTour G x y p then walkWeight G p else 0 := by
        intro k
        rw [tsum_fintype]
        change (∑ p : {p : Fin (k + 1) → Fin n // weissTour G x y p}, walkWeight G p.val) = _
        rw [← Finset.sum_filter]
        exact (Finset.sum_subtype (Finset.univ.filter (weissTour G x y)) (by simp) (fun p => walkWeight G p)).symm
      simp_rw [hfin]
      rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
      refine iSup_le fun N => ?_
      refine le_iSup_of_le (N + 1) ?_
      rw [Finset.sum_range_succ']
      exact le_add_of_le_of_nonneg le_rfl bot_le
    exact (ENNReal.tsum_le_tsum hstep_m).trans hw_shift
  have hsum_ge : ((G.neighborSet x).ncard : ENNReal) * (1 / ((n - 1 : ℕ) : ENNReal)) + walkWeight G q0 ≤
      ∑ u : Fin n, (if G.Adj x u then
        ∑' m : ℕ, ∑ q : Fin (m + 1) → Fin n,
          if semiTour G u x y q then walkWeight G q else 0 else 0) := by
    have hcard : ((G.neighborSet x).ncard : ENNReal) * (1 / ((n - 1 : ℕ) : ENNReal)) =
        ∑ u : Fin n, if G.Adj x u then 1 / ((n - 1 : ℕ) : ENNReal) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hc : (Finset.univ.filter (fun u : Fin n => G.Adj x u)).card = (G.neighborSet x).ncard := by
        rw [← Set.ncard_coe_finset]; congr 1; ext u; simp [SimpleGraph.neighborSet]
      exact_mod_cast hc.symm
    rw [hcard]
    calc (∑ u : Fin n, if G.Adj x u then 1 / ((n - 1 : ℕ) : ENNReal) else 0) + walkWeight G q0
      = ∑ u : Fin n, ((if G.Adj x u then 1 / ((n - 1 : ℕ) : ENNReal) else 0) +
          (if u = u0 then walkWeight G q0 else 0)) := by
          rw [Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single u0]
          · simp
          · intro u _ hu; simp [hu]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ ≤ ∑ u : Fin n, (if G.Adj x u then
            ∑' m : ℕ, ∑ q : Fin (m + 1) → Fin n,
              if semiTour G u x y q then walkWeight G q else 0 else 0) := by
          apply Finset.sum_le_sum
          intro u _
          by_cases hu : G.Adj x u
          · have huy : u ≠ y := fun h => hnadj (h ▸ hu)
            have hun : weissLast G u y = 1 / ((n - 1 : ℕ) : ENNReal) := by
              rw [hunif u y, if_neg huy]
            by_cases huu0 : u = u0
            · subst huu0
              rw [if_pos hu, if_pos rfl, if_pos hu, ← hun]
              exact hsemi_u0
            · rw [if_pos hu, if_neg huu0, add_zero, if_pos hu, ← hun]
              exact hsemi_le u hu
          · have huu0 : u ≠ u0 := fun h => hu (h ▸ hu0)
            rw [if_neg hu, if_neg huu0, add_zero, if_neg hu]
  have hfinal : 1 / ((n - 1 : ℕ) : ENNReal) + ((G.neighborSet x).ncard : ENNReal)⁻¹ * walkWeight G q0 ≤
      1 / ((n - 1 : ℕ) : ENNReal) := by
    have hmul := mul_le_mul_of_nonneg_left hsum_ge (bot_le : (0 : ENNReal) ≤ ((G.neighborSet x).ncard : ENNReal)⁻¹)
    rw [mul_add, ← mul_assoc, ENNReal.inv_mul_cancel (deg_ne_zero_ennreal hn2 G hG x) (ENNReal.natCast_ne_top _),
      one_mul] at hmul
    have hwx : weissLast G x y = 1 / ((n - 1 : ℕ) : ENNReal) := by rw [hunif x y, if_neg hxy]
    exact hmul.trans (hfirst_step.trans (le_of_eq hwx))
  have hpos : (0 : ENNReal) < ((G.neighborSet x).ncard : ENNReal)⁻¹ * walkWeight G q0 :=
    ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) (ne_of_gt (walkWeight_pos G q0))
  have hne_top : (1 / ((n - 1 : ℕ) : ENNReal)) ≠ ⊤ := by
    rw [one_div]
    exact ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (by omega))
  have hlt : 1 / ((n - 1 : ℕ) : ENNReal) <
      1 / ((n - 1 : ℕ) : ENNReal) + ((G.neighborSet x).ncard : ENNReal)⁻¹ * walkWeight G q0 :=
    ENNReal.lt_add_right hne_top (ne_of_gt hpos)
  exact not_lt_of_ge hfinal hlt

private def isNonCut {V : Type*} (G : SimpleGraph V) (v : V) : Prop :=
  (G.induce {u : V | u ≠ v}).Connected

private lemma walk_induce_of_avoid {V : Type*} {G : SimpleGraph V} {S : Set V}
    {a b : V} (p : G.Walk a b) (hp : ∀ v ∈ p.support, v ∈ S) :
    (G.induce S).Reachable ⟨a, hp a (SimpleGraph.Walk.start_mem_support p)⟩
      ⟨b, hp b (SimpleGraph.Walk.end_mem_support p)⟩ := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v w hadj rest ih =>
    have hu : u ∈ S := hp u (by simp)
    have hrest : ∀ z ∈ rest.support, z ∈ S := fun z hz => hp z (by simp [hz])
    have hv : v ∈ S := hrest v (SimpleGraph.Walk.start_mem_support rest)
    have hstep : (G.induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
    exact hstep.reachable.trans (ih hrest)

private lemma induce_reachable_mono {V : Type*} {G : SimpleGraph V} {S T : Set V}
    (hST : S ⊆ T) {a b : {v : V // v ∈ S}} (hr : (G.induce S).Reachable a b) :
    (G.induce T).Reachable ⟨a.val, hST a.2⟩ ⟨b.val, hST b.2⟩ := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v w hadj _ ih =>
    have hstep : (G.induce T).Adj ⟨u.val, hST u.2⟩ ⟨v.val, hST v.2⟩ := hadj
    exact hstep.reachable.trans ih

private def induce_iso_inter {V : Type*} (G : SimpleGraph V) (S : Set V) (a : {v : V // v ∈ S}) :
    ((G.induce S).induce {u : {v : V // v ∈ S} | u ≠ a}) ≃g
      G.induce {v : V | v ∈ S ∧ v ≠ a.val} :=
  { toFun := fun ⟨⟨v, hv⟩, hne⟩ => ⟨v, hv, fun h => hne (Subtype.ext h)⟩
    invFun := fun ⟨v, hv, hne⟩ => ⟨⟨v, hv⟩, fun h => hne (congrArg Subtype.val h)⟩
    left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
    right_inv := fun ⟨_, _, _⟩ => rfl
    map_rel_iff' := fun {_ _} => Iff.rfl }

open Classical in
private lemma exists_two_nonCut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    ∃ u v : V, u ≠ v ∧ isNonCut G u ∧ isNonCut G v := by
  have hex_pair : ∃ a b : V, G.Adj a b := by
    have ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
    obtain ⟨p⟩ := hG a b
    cases p with
    | nil => exact absurd rfl hab
    | @cons _ c _ hadj _ => exact ⟨a, c, hadj⟩
  let good : ℕ → Prop := fun m =>
    ∃ l : List V, l.length = m ∧ 2 ≤ m ∧ l.Nodup ∧ l.IsChain G.Adj
  have hgood_ne : ∃ m : ℕ, good m := by
    rcases hex_pair with ⟨a, b, hab⟩
    exact ⟨2, [a, b], rfl, le_rfl, by simp [G.ne_of_adj hab], by simp [hab]⟩
  have hgood_bdd : ∀ m, good m → m ≤ Fintype.card V := by
    rintro m ⟨l, rfl, _, hnd, _⟩
    exact List.Nodup.length_le_card hnd
  let maxLen := (Finset.range (Fintype.card V + 1)).filter good |>.max' (by
    rcases hgood_ne with ⟨m, hm⟩
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hgood_bdd m hm)), hm⟩⟩)
  have hmax_mem : maxLen ∈ (Finset.range (Fintype.card V + 1)).filter good := Finset.max'_mem _ _
  have hmax_good : good maxLen := (Finset.mem_filter.mp hmax_mem).2
  have hmax_le : ∀ m, good m → m ≤ maxLen := fun m hm =>
    Finset.le_max' _ m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hgood_bdd m hm)), hm⟩)
  have hhead_nonCut : ∀ (l : List V), l.length = maxLen → ∀ (hlen2 : 2 ≤ l.length), l.Nodup → l.IsChain G.Adj →
      isNonCut G (l.head (by intro h; subst h; simp at hlen2)) := by
    intro l hlen hlen2 hnd hch
    cases l with
    | nil => simp at hlen2
    | cons a tail =>
      cases tail with
      | nil => simp at hlen2
      | cons b rest =>
        simp only [List.head_cons]
        have ha_not_mem : a ∉ b :: rest := (List.nodup_cons.mp hnd).1
        have hba_ne : b ≠ a := fun h => ha_not_mem (by simp [h])
        have htail_ch : (b :: rest).IsChain G.Adj := (List.isChain_cons_cons.mp hch).2
        have htail_reach : ∀ z ∈ b :: rest, ∀ hz : z ≠ a,
            (G.induce {v : V | v ≠ a}).Reachable ⟨b, hba_ne⟩ ⟨z, hz⟩ := by
          have hgen : ∀ (L : List V) (x : V) (hx : x ≠ a),
              (x :: L).IsChain G.Adj → a ∉ x :: L →
              ∀ z ∈ x :: L, ∀ hz : z ≠ a,
                (G.induce {v : V | v ≠ a}).Reachable ⟨x, hx⟩ ⟨z, hz⟩ := by
            intro L
            induction L with
            | nil =>
              intro x hx _ _ z hz hz'
              have hzx : z = x := by simpa using hz
              subst hzx; exact SimpleGraph.Reachable.refl _
            | cons c cs ih =>
              intro x hx hchL hnot z hz hz'
              rcases List.mem_cons.mp hz with rfl | hzc
              · exact SimpleGraph.Reachable.refl _
              · have hc_ne : c ≠ a := fun h => hnot (by simp [h])
                have hxc : (G.induce {v : V | v ≠ a}).Adj ⟨x, hx⟩ ⟨c, hc_ne⟩ :=
                  (List.isChain_cons_cons.mp hchL).1
                exact hxc.reachable.trans (ih c hc_ne (List.isChain_cons_cons.mp hchL).2
                  (fun h => hnot (by simp [h])) z hzc hz')
          exact hgen rest b hba_ne htail_ch ha_not_mem
        haveI : Nonempty ↑{u : V | u ≠ a} := ⟨⟨b, hba_ne⟩⟩
        refine SimpleGraph.Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_
        have hreach_b : ∀ w : V, ∀ hw : w ≠ a,
            (G.induce {v : V | v ≠ a}).Reachable ⟨w, hw⟩ ⟨b, hba_ne⟩ := by
          intro w hw
          by_contra hnr
          obtain ⟨p⟩ := hG w b
          have ha_in : a ∈ p.support := by
            by_contra ha_not
            exact hnr (walk_induce_of_avoid p (fun v hv (hEq : v = a) => ha_not (hEq ▸ hv)))
          rw [SimpleGraph.Walk.mem_support_iff_exists_getVert] at ha_in
          let i0 := Nat.find ha_in
          have hi0_spec : p.getVert i0 = a ∧ i0 ≤ p.length := Nat.find_spec ha_in
          have hi0_min : ∀ j < i0, p.getVert j ≠ a := fun j hj hEq =>
            Nat.find_min ha_in hj ⟨hEq, by omega⟩
          have hi0_pos : 0 < i0 := by
            by_contra h0
            have hz : i0 = 0 := by omega
            have := hi0_spec.1
            rw [hz, SimpleGraph.Walk.getVert_zero] at this
            exact hw this
          let u := p.getVert (i0 - 1)
          have hu_ne_a : u ≠ a := hi0_min (i0 - 1) (by omega)
          have hu_adj_a : G.Adj u a := by
            have hlt : i0 - 1 < p.length := by omega
            have := p.adj_getVert_succ hlt
            have hsucc : i0 - 1 + 1 = i0 := by omega
            rw [hsucc, hi0_spec.1] at this
            exact this
          have hw_reach_u : (G.induce {v : V | v ≠ a}).Reachable ⟨w, hw⟩ ⟨u, hu_ne_a⟩ := by
            have hwalk_j : ∀ j : ℕ, ∀ hj : j < i0,
                (G.induce {v : V | v ≠ a}).Reachable ⟨w, hw⟩ ⟨p.getVert j, hi0_min j hj⟩ := by
              intro j
              induction j with
              | zero =>
                intro hj
                have h0 : p.getVert 0 = w := SimpleGraph.Walk.getVert_zero p
                have heq : (⟨p.getVert 0, hi0_min 0 hj⟩ : {v : V // v ≠ a}) = ⟨w, hw⟩ := Subtype.ext h0
                rw [heq]
              | succ j ihj =>
                intro hj
                have hjlt : j < i0 := by omega
                have hstep : (G.induce {v : V | v ≠ a}).Adj
                    ⟨p.getVert j, hi0_min j hjlt⟩ ⟨p.getVert (j + 1), hi0_min (j + 1) hj⟩ :=
                  p.adj_getVert_succ (by omega)
                exact (ihj hjlt).trans hstep.reachable
            exact hwalk_j (i0 - 1) (by omega)
          have hu_not_tail : u ∉ b :: rest := by
            intro hu_mem
            exact hnr (hw_reach_u.trans (htail_reach u hu_mem hu_ne_a).symm)
          have hu_not_l : u ∉ a :: b :: rest := by
            simp [hu_ne_a, hu_not_tail]
          have hbig : good (maxLen + 1) := by
            refine ⟨u :: a :: b :: rest, by simp [hlen], by omega,
              List.nodup_cons.mpr ⟨hu_not_l, hnd⟩,
              List.isChain_cons_cons.mpr ⟨hu_adj_a, hch⟩⟩
          have hle := hmax_le (maxLen + 1) hbig
          omega
        exact (hreach_b x hx).trans (hreach_b y hy).symm
  rcases hmax_good with ⟨l, hlen, hlen2, hnd, hch⟩
  have hl_ne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hrev_ne : l.reverse ≠ [] := by simp [hl_ne]
  have hu : isNonCut G (l.head hl_ne) := hhead_nonCut l hlen (by omega) hnd hch
  have hv : isNonCut G (l.reverse.head hrev_ne) := by
    apply hhead_nonCut l.reverse (by simp [hlen]) (by simp; omega) (List.nodup_reverse.mpr hnd)
    exact List.isChain_reverse.mpr (by
      have hsym : ∀ a b : V, G.Adj a b ↔ G.Adj b a := fun a b => G.adj_comm a b
      simpa [hsym] using hch)
  have hne_ends : l.head hl_ne ≠ l.reverse.head hrev_ne := by
    cases l with
    | nil => exact absurd rfl hl_ne
    | cons a tail =>
      have htail_ne : tail ≠ [] := by
        intro h; subst h; simp at hlen; omega
      rw [List.head_cons, List.head_reverse]
      have hlast_mem : (a :: tail).getLast hl_ne ∈ tail := by
        rw [List.getLast_cons htail_ne]
        exact List.getLast_mem htail_ne
      exact fun h => (List.nodup_cons.mp hnd).1 (h ▸ hlast_mem)
  exact ⟨l.head hl_ne, l.reverse.head hrev_ne, hne_ends, hu, hv⟩

open Classical in
private lemma comp_of_induce_connected {V : Type*} (G : SimpleGraph V) (S : Set V)
    (u0 : {v : V // v ∈ S}) :
    (G.induce {v : V | ∃ hv : v ∈ S, (G.induce S).Reachable u0 ⟨v, hv⟩}).Connected := by
  let C : Set V := {v : V | ∃ hv : v ∈ S, (G.induce S).Reachable u0 ⟨v, hv⟩}
  haveI : Nonempty {v : V // v ∈ C} := ⟨⟨u0.val, u0.2, SimpleGraph.Reachable.refl _⟩⟩
  refine SimpleGraph.Connected.mk fun ⟨x, hxS, hxr⟩ ⟨y, hyS, hyr⟩ => ?_
  obtain ⟨p⟩ := hxr.symm.trans hyr
  have hmap : ∀ (s t : {v : V // v ∈ S}) (q : (G.induce S).Walk s t)
      (hs : (G.induce S).Reachable u0 s),
      (G.induce C).Reachable ⟨s.val, s.2, hs⟩ ⟨t.val, t.2, hs.trans q.reachable⟩ := by
    intro s t q hs
    induction q with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons p1 p2 p3 hadj rest ih =>
      have hp2 : (G.induce S).Reachable u0 p2 := hs.trans hadj.reachable
      have hstep : (G.induce C).Adj ⟨p1.val, p1.2, hs⟩ ⟨p2.val, p2.2, hp2⟩ := hadj
      exact hstep.reachable.trans (ih hp2)
  exact hmap ⟨x, hxS⟩ ⟨y, hyS⟩ p hxr

open Classical in
private lemma two_connected_of_nonadj_cut {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n))
    (hG : G.Connected)
    (hcut : ∀ x y : Fin n, x ≠ y → ¬ G.Adj x y → ¬ (G.induce {v : Fin n | v ≠ x ∧ v ≠ y}).Connected) :
    ∀ c : Fin n, isNonCut G c := by
  intro c
  by_contra hnot
  let S : Set (Fin n) := {v : Fin n | v ≠ c}
  let H := G.induce S
  have hne_sub : Nonempty {v : Fin n // v ∈ S} := by
    by_cases h0 : c.val = 0
    · exact ⟨⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩⟩
    · exact ⟨⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩⟩
  have hdisc : ∃ u0 v0 : {v : Fin n // v ∈ S}, ¬ H.Reachable u0 v0 := by
    by_contra hall
    push Not at hall
    exact hnot (SimpleGraph.Connected.mk hall)
  rcases hdisc with ⟨u0, v0, huv0⟩
  let A : Set (Fin n) := {v : Fin n | ∃ hv : v ∈ S, H.Reachable u0 ⟨v, hv⟩}
  let B : Set (Fin n) := {v : Fin n | ∃ hv : v ∈ S, H.Reachable v0 ⟨v, hv⟩}
  have hA_conn : (G.induce A).Connected := comp_of_induce_connected G S u0
  have hB_conn : (G.induce B).Connected := comp_of_induce_connected G S v0
  have hcomp_adj_c : ∀ (z0 : {v : Fin n // v ∈ S}),
      ∃ z : Fin n, ∃ hz : z ∈ S, H.Reachable z0 ⟨z, hz⟩ ∧ G.Adj c z := by
    intro z0
    obtain ⟨p⟩ := hG z0.val c
    have hc_in : c ∈ p.support := SimpleGraph.Walk.end_mem_support p
    rw [SimpleGraph.Walk.mem_support_iff_exists_getVert] at hc_in
    let i0 := Nat.find hc_in
    have hi0_spec : p.getVert i0 = c ∧ i0 ≤ p.length := Nat.find_spec hc_in
    have hi0_min : ∀ j < i0, p.getVert j ≠ c := fun j hj hEq =>
      Nat.find_min hc_in hj ⟨hEq, by omega⟩
    have hi0_pos : 0 < i0 := by
      by_contra h0
      have hz : i0 = 0 := by omega
      have := hi0_spec.1
      rw [hz, SimpleGraph.Walk.getVert_zero] at this
      exact z0.2 this
    let z := p.getVert (i0 - 1)
    have hz_ne : z ≠ c := hi0_min (i0 - 1) (by omega)
    have hadj : G.Adj z c := by
      have := p.adj_getVert_succ (by omega : i0 - 1 < p.length)
      have hsucc : i0 - 1 + 1 = i0 := by omega
      rw [hsucc, hi0_spec.1] at this
      exact this
    have hreach : H.Reachable z0 ⟨z, hz_ne⟩ := by
      have hwalk_j : ∀ j : ℕ, ∀ hj : j < i0,
          H.Reachable z0 ⟨p.getVert j, hi0_min j hj⟩ := by
        intro j
        induction j with
        | zero =>
          intro hj
          have h0 : p.getVert 0 = z0.val := SimpleGraph.Walk.getVert_zero p
          have heq : (⟨p.getVert 0, hi0_min 0 hj⟩ : {v : Fin n // v ∈ S}) = z0 := Subtype.ext h0
          rw [heq]
        | succ j ihj =>
          intro hj
          have hjlt : j < i0 := by omega
          have hstep : H.Adj ⟨p.getVert j, hi0_min j hjlt⟩
              ⟨p.getVert (j + 1), hi0_min (j + 1) hj⟩ := p.adj_getVert_succ (by omega)
          exact (ihj hjlt).trans hstep.reachable
      exact hwalk_j (i0 - 1) (by omega)
    exact ⟨z, hz_ne, hreach, hadj.symm⟩
  have hpick : ∀ (C : Set (Fin n)) (_hC_conn : (G.induce C).Connected)
      (ac : Fin n) (_hac_mem : ac ∈ C),
      ∃ a : Fin n, a ∈ C ∧
        ∀ v : Fin n, v ∈ C → v ≠ a →
          ∃ hne : ac ≠ a, (G.induce {w : Fin n | w ∈ C ∧ w ≠ a}).Connected := by
    intro C hC_conn ac hac_mem
    by_cases hcard : 2 ≤ Fintype.card {w : Fin n // w ∈ C}
    · obtain ⟨w1, w2, hwne, hnc1, hnc2⟩ := exists_two_nonCut (G.induce C) hC_conn hcard
      by_cases h1 : w1.val = ac
      · refine ⟨w2.val, w2.2, fun _ _ _ => ?_⟩
        refine ⟨fun h => hwne (Subtype.ext (h1.trans h)), ?_⟩
        exact (induce_iso_inter G C w2).connected_iff.mp hnc2
      · refine ⟨w1.val, w1.2, fun _ _ _ => ?_⟩
        refine ⟨Ne.symm h1, ?_⟩
        exact (induce_iso_inter G C w1).connected_iff.mp hnc1
    · refine ⟨ac, hac_mem, fun v hv hne => ?_⟩
      exfalso
      have hcard_le : Fintype.card {w : Fin n // w ∈ C} ≤ 1 := by omega
      have hsub : Subsingleton {w : Fin n // w ∈ C} := Fintype.card_le_one_iff_subsingleton.mp hcard_le
      exact hne (congrArg Subtype.val (hsub.elim ⟨v, hv⟩ ⟨ac, hac_mem⟩))
  obtain ⟨ac, hac_ne, hac_r, hac_adj⟩ := hcomp_adj_c u0
  obtain ⟨bc, hbc_ne, hbc_r, hbc_adj⟩ := hcomp_adj_c v0
  obtain ⟨a, ha_mem, ha_spec⟩ := hpick A hA_conn ac ⟨hac_ne, hac_r⟩
  obtain ⟨b, hb_mem, hb_spec⟩ := hpick B hB_conn bc ⟨hbc_ne, hbc_r⟩
  rcases ha_mem with ⟨ha_ne_c, ha_r⟩
  rcases hb_mem with ⟨hb_ne_c, hb_r⟩
  have hab_ne : a ≠ b := by
    intro h; subst h; exact huv0 (ha_r.trans hb_r.symm)
  have hab_nadj : ¬ G.Adj a b := by
    intro hadj
    have hstep : H.Adj ⟨a, ha_ne_c⟩ ⟨b, hb_ne_c⟩ := hadj
    exact huv0 (ha_r.trans (hstep.reachable.trans hb_r.symm))
  apply hcut a b hab_ne hab_nadj
  let T : Set (Fin n) := {v : Fin n | v ≠ a ∧ v ≠ b}
  have hcT : c ∈ T := ⟨ha_ne_c.symm, hb_ne_c.symm⟩
  haveI : Nonempty {v : Fin n // v ∈ T} := ⟨⟨c, hcT⟩⟩
  refine SimpleGraph.Connected.mk fun x y => ?_
  have hreach_c : ∀ z : {v : Fin n // v ∈ T}, (G.induce T).Reachable z ⟨c, hcT⟩ := by
    intro ⟨z, hz_ne_a, hz_ne_b⟩
    by_cases hzc : z = c
    · subst hzc; exact SimpleGraph.Reachable.refl _
    · by_cases hzA : z ∈ A
      · obtain ⟨hac_ne_a, hA'_conn⟩ := ha_spec z hzA hz_ne_a
        have hA'_sub : {w : Fin n | w ∈ A ∧ w ≠ a} ⊆ T := fun w ⟨⟨hw_ne, hwr⟩, hwa⟩ =>
          ⟨hwa, fun hwb => huv0 (hwr.trans (show H.Reachable v0 ⟨w, hw_ne⟩ from by subst hwb; exact hb_r).symm)⟩
        have hr1 : (G.induce T).Reachable ⟨z, hz_ne_a, hz_ne_b⟩ ⟨ac, hA'_sub ⟨⟨hac_ne, hac_r⟩, hac_ne_a⟩⟩ :=
          induce_reachable_mono hA'_sub (hA'_conn ⟨z, hzA, hz_ne_a⟩ ⟨ac, ⟨hac_ne, hac_r⟩, hac_ne_a⟩)
        have hstep : (G.induce T).Adj ⟨ac, hA'_sub ⟨⟨hac_ne, hac_r⟩, hac_ne_a⟩⟩ ⟨c, hcT⟩ := hac_adj.symm
        exact hr1.trans hstep.reachable
      · by_cases hzB : z ∈ B
        · obtain ⟨hbc_ne_b, hB'_conn⟩ := hb_spec z hzB hz_ne_b
          have hB'_sub : {w : Fin n | w ∈ B ∧ w ≠ b} ⊆ T := fun w ⟨⟨hw_ne, hwr⟩, hwb⟩ =>
            ⟨fun hwa => huv0 ((show H.Reachable u0 ⟨w, hw_ne⟩ from by subst hwa; exact ha_r).trans hwr.symm), hwb⟩
          have hr1 : (G.induce T).Reachable ⟨z, hz_ne_a, hz_ne_b⟩ ⟨bc, hB'_sub ⟨⟨hbc_ne, hbc_r⟩, hbc_ne_b⟩⟩ :=
            induce_reachable_mono hB'_sub (hB'_conn ⟨z, hzB, hz_ne_b⟩ ⟨bc, ⟨hbc_ne, hbc_r⟩, hbc_ne_b⟩)
          have hstep : (G.induce T).Adj ⟨bc, hB'_sub ⟨⟨hbc_ne, hbc_r⟩, hbc_ne_b⟩⟩ ⟨c, hcT⟩ := hbc_adj.symm
          exact hr1.trans hstep.reachable
        · obtain ⟨zc, hzc_ne, hzc_r, hzc_adj⟩ := hcomp_adj_c ⟨z, hzc⟩
          let D : Set (Fin n) := {w : Fin n | ∃ hw : w ∈ S, H.Reachable ⟨z, hzc⟩ ⟨w, hw⟩}
          have hD_conn : (G.induce D).Connected := comp_of_induce_connected G S ⟨z, hzc⟩
          have hD_sub : D ⊆ T := by
            rintro w ⟨hw_ne, hwr⟩
            refine ⟨fun hwa => hzA ⟨hzc, ha_r.trans (show H.Reachable ⟨z, hzc⟩ ⟨a, ha_ne_c⟩ from by
              have : (⟨a, ha_ne_c⟩ : {v : Fin n // v ∈ S}) = ⟨w, hw_ne⟩ := Subtype.ext hwa.symm
              rw [this]; exact hwr).symm⟩,
              fun hwb => hzB ⟨hzc, hb_r.trans (show H.Reachable ⟨z, hzc⟩ ⟨b, hb_ne_c⟩ from by
              have : (⟨b, hb_ne_c⟩ : {v : Fin n // v ∈ S}) = ⟨w, hw_ne⟩ := Subtype.ext hwb.symm
              rw [this]; exact hwr).symm⟩⟩
          have hr1 : (G.induce T).Reachable ⟨z, hz_ne_a, hz_ne_b⟩ ⟨zc, hD_sub ⟨hzc_ne, hzc_r⟩⟩ :=
            induce_reachable_mono hD_sub (hD_conn ⟨z, hzc, SimpleGraph.Reachable.refl _⟩ ⟨zc, hzc_ne, hzc_r⟩)
          have hstep : (G.induce T).Adj ⟨zc, hD_sub ⟨hzc_ne, hzc_r⟩⟩ ⟨c, hcT⟩ := hzc_adj.symm
          exact hr1.trans hstep.reachable
  exact (hreach_c x).trans (hreach_c y).symm

open Classical in
private lemma exists_deg_two_of_nonadj_cut {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n))
    (hG : G.Connected) (hnotcomp : ¬ weissComplete G)
    (hcut : ∀ x y : Fin n, x ≠ y → ¬ G.Adj x y → ¬ (G.induce {v : Fin n | v ≠ x ∧ v ≠ y}).Connected) :
    ∃ z x y : Fin n, x ≠ y ∧ ¬ G.Adj x y ∧ G.neighborSet z = {x, y} := by
  have h2conn : ∀ c : Fin n, isNonCut G c := two_connected_of_nonadj_cut hn G hG hcut
  have hex_nonadj : ∃ x y : Fin n, x ≠ y ∧ ¬ G.Adj x y := by
    unfold weissComplete at hnotcomp
    push Not at hnotcomp
    exact hnotcomp
  let compSize : ℕ → Prop := fun m =>
    ∃ x y : Fin n, x ≠ y ∧ ¬ G.Adj x y ∧
      ∃ u0 : {v : Fin n // v ≠ x ∧ v ≠ y},
        Fintype.card {v : Fin n // ∃ hv : v ≠ x ∧ v ≠ y,
          (G.induce {w : Fin n | w ≠ x ∧ w ≠ y}).Reachable u0 ⟨v, hv⟩} = m
  have hcs_ne : ∃ m : ℕ, compSize m := by
    rcases hex_nonadj with ⟨x, y, hxy, hnadj⟩
    have hex_u : ∃ u : Fin n, u ≠ x ∧ u ≠ y := by
      have hcard_lt : ({x, y} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        calc ({x, y} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
          _ < n := by omega
      obtain ⟨u, _, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      exact ⟨u, hu.1, hu.2⟩
    rcases hex_u with ⟨u, hu⟩
    exact ⟨_, x, y, hxy, hnadj, ⟨u, hu⟩, rfl⟩
  let m0 := Nat.find hcs_ne
  have hm0_spec : compSize m0 := Nat.find_spec hcs_ne
  have hm0_min : ∀ m, compSize m → m0 ≤ m := fun m hm => Nat.find_min' hcs_ne hm
  rcases hm0_spec with ⟨x, y, hxy, hnadj, u0, hcard1⟩
  let Sxy : Set (Fin n) := {w : Fin n | w ≠ x ∧ w ≠ y}
  let Hxy := G.induce Sxy
  let C1 : Set (Fin n) := {v : Fin n | ∃ hv : v ∈ Sxy, Hxy.Reachable u0 ⟨v, hv⟩}
  have hC1_conn : (G.induce C1).Connected := comp_of_induce_connected G Sxy u0
  have hC1_ne : 0 < m0 := by
    rw [← hcard1]
    exact Fintype.card_pos_iff.mpr ⟨⟨u0.val, u0.2, SimpleGraph.Reachable.refl _⟩⟩
  have hC1_eq_one : m0 = 1 := by
    by_contra hm0_ne
    have hm0_ge2 : 2 ≤ m0 := by omega
    have hcard1' : 2 ≤ Fintype.card {v : Fin n // v ∈ C1} := by rw [← hcard1] at hm0_ge2; exact hm0_ge2
    have hdisc : ∃ v0 : {v : Fin n // v ∈ Sxy}, ¬ Hxy.Reachable u0 v0 := by
      by_contra hall
      push Not at hall
      haveI : Nonempty {v : Fin n // v ∈ Sxy} := ⟨u0⟩
      exact hcut x y hxy hnadj (SimpleGraph.Connected.mk fun a b => (hall a).symm.trans (hall b))
    rcases hdisc with ⟨v0, hv0_nr⟩
    let C2 : Set (Fin n) := {v : Fin n | ∃ hv : v ∈ Sxy, Hxy.Reachable v0 ⟨v, hv⟩}
    have hC2_conn : (G.induce C2).Connected := comp_of_induce_connected G Sxy v0
    have hcard2' : 2 ≤ Fintype.card {v : Fin n // v ∈ C2} := by
      have hm2 : m0 ≤ Fintype.card {v : Fin n // v ∈ C2} :=
        hm0_min _ ⟨x, y, hxy, hnadj, v0, rfl⟩
      omega
    obtain ⟨w1, w2, hwne, hnc1, hnc2⟩ := exists_two_nonCut (G.induce C1) hC1_conn hcard1'
    obtain ⟨v1, _, _, hnc_v1, _⟩ := exists_two_nonCut (G.induce C2) hC2_conn hcard2'
    have hC1_adj_xy : ∀ z : Fin n, z = x ∨ z = y → ∃ a ∈ C1, G.Adj z a := by
      intro z hz
      let other := if z = x then y else x
      have hother_ne : z ≠ other := by
        rcases hz with rfl | rfl
        · simp only [other, ite_true]; exact hxy
        · simp only [other, hxy.symm, ite_false]; exact hxy.symm
      have hnc_other : (G.induce {v : Fin n | v ≠ other}).Connected := h2conn other
      obtain ⟨p⟩ := hnc_other ⟨u0.val, by
        rcases hz with rfl | rfl
        · simp only [other, ite_true]; exact u0.2.2
        · simp only [other, hxy.symm, ite_false]; exact u0.2.1⟩ ⟨z, hother_ne⟩
      have hz_in : (⟨z, hother_ne⟩ : {v : Fin n // v ≠ other}) ∈ p.support :=
        SimpleGraph.Walk.end_mem_support p
      rw [SimpleGraph.Walk.mem_support_iff_exists_getVert] at hz_in
      let i0 := Nat.find hz_in
      have hi0_spec : p.getVert i0 = ⟨z, hother_ne⟩ ∧ i0 ≤ p.length := Nat.find_spec hz_in
      have hi0_min : ∀ j < i0, (p.getVert j).val ≠ z := fun j hj hEq =>
        Nat.find_min hz_in hj ⟨Subtype.ext hEq, by omega⟩
      have hi0_pos : 0 < i0 := by
        by_contra h0
        have h0' : i0 = 0 := by omega
        have := congrArg Subtype.val hi0_spec.1
        rw [h0', SimpleGraph.Walk.getVert_zero] at this
        rcases hz with rfl | rfl
        · exact u0.2.1 this
        · exact u0.2.2 this
      let a := (p.getVert (i0 - 1)).val
      have ha_ne_z : a ≠ z := hi0_min (i0 - 1) (by omega)
      have ha_ne_o : a ≠ other := (p.getVert (i0 - 1)).2
      have ha_S : a ∈ Sxy := by
        rcases hz with rfl | rfl
        · exact ⟨ha_ne_z, by simpa [other] using ha_ne_o⟩
        · exact ⟨by simpa [other, hxy.symm] using ha_ne_o, ha_ne_z⟩
      have ha_adj : G.Adj a z := by
        have := p.adj_getVert_succ (by omega : i0 - 1 < p.length)
        have hsucc : i0 - 1 + 1 = i0 := by omega
        rw [hsucc, hi0_spec.1] at this
        exact this
      have ha_reach : Hxy.Reachable u0 ⟨a, ha_S⟩ := by
        have hwalk_j : ∀ j : ℕ, ∀ hj : j < i0,
            Hxy.Reachable u0 ⟨(p.getVert j).val, by
              have hnz : (p.getVert j).val ≠ z := hi0_min j hj
              have hno : (p.getVert j).val ≠ other := (p.getVert j).2
              rcases hz with rfl | rfl
              · exact ⟨hnz, by simpa [other] using hno⟩
              · exact ⟨by simpa [other, hxy.symm] using hno, hnz⟩⟩ := by
          intro j
          induction j with
          | zero =>
            intro hj
            have h0 : (p.getVert 0).val = u0.val := congrArg Subtype.val (SimpleGraph.Walk.getVert_zero p)
            have heq : (⟨(p.getVert 0).val, by
              have hnz : (p.getVert 0).val ≠ z := hi0_min 0 hj
              have hno : (p.getVert 0).val ≠ other := (p.getVert 0).2
              rcases hz with rfl | rfl
              · exact ⟨hnz, by simpa [other] using hno⟩
              · exact ⟨by simpa [other, hxy.symm] using hno, hnz⟩⟩ : {v : Fin n // v ∈ Sxy}) = u0 := Subtype.ext h0
            rw [heq]
          | succ j ihj =>
            intro hj
            have hjlt : j < i0 := by omega
            have hstep : Hxy.Adj ⟨(p.getVert j).val, by
              have hnz : (p.getVert j).val ≠ z := hi0_min j hjlt
              have hno : (p.getVert j).val ≠ other := (p.getVert j).2
              rcases hz with rfl | rfl
              · exact ⟨hnz, by simpa [other] using hno⟩
              · exact ⟨by simpa [other, hxy.symm] using hno, hnz⟩⟩
              ⟨(p.getVert (j + 1)).val, by
              have hnz : (p.getVert (j + 1)).val ≠ z := hi0_min (j + 1) hj
              have hno : (p.getVert (j + 1)).val ≠ other := (p.getVert (j + 1)).2
              rcases hz with rfl | rfl
              · exact ⟨hnz, by simpa [other] using hno⟩
              · exact ⟨by simpa [other, hxy.symm] using hno, hnz⟩⟩ := p.adj_getVert_succ (by omega)
            exact (ihj hjlt).trans hstep.reachable
        exact hwalk_j (i0 - 1) (by omega)
      exact ⟨a, ⟨ha_S, ha_reach⟩, ha_adj.symm⟩
    have huniq_nbr : ∀ (u : {v : Fin n // v ∈ C1}), isNonCut (G.induce C1) u →
        (∀ a ∈ C1, a ≠ u.val → ¬ G.Adj x a) ∨ (∀ a ∈ C1, a ≠ u.val → ¬ G.Adj y a) := by
      intro u hnc_u
      by_contra hboth
      push Not at hboth
      rcases hboth with ⟨⟨ax, hax_C1, hax_ne, hax_adj⟩, ⟨ay, hay_C1, hay_ne, hay_adj⟩⟩
      have huv_ne : u.val ≠ v1.val := by
        intro h; rcases u.2 with ⟨huS, hur⟩; rcases v1.2 with ⟨hvS, hvr⟩
        exact hv0_nr (hur.trans (show Hxy.Reachable v0 ⟨u.val, huS⟩ from by
          have : (⟨u.val, huS⟩ : {v : Fin n // v ∈ Sxy}) = ⟨v1.val, hvS⟩ := Subtype.ext h
          rw [this]; exact hvr).symm)
      have huv_nadj : ¬ G.Adj u.val v1.val := by
        intro hadj; rcases u.2 with ⟨huS, hur⟩; rcases v1.2 with ⟨hvS, hvr⟩
        have hstep : Hxy.Adj ⟨u.val, huS⟩ ⟨v1.val, hvS⟩ := hadj
        exact hv0_nr (hur.trans (hstep.reachable.trans hvr.symm))
      apply hcut u.val v1.val huv_ne huv_nadj
      let T : Set (Fin n) := {w : Fin n | w ≠ u.val ∧ w ≠ v1.val}
      have hxT : x ∈ T := ⟨u.2.1.1.symm, v1.2.1.1.symm⟩
      have hyT : y ∈ T := ⟨u.2.1.2.symm, v1.2.1.2.symm⟩
      have hC1'_conn : (G.induce {w : Fin n | w ∈ C1 ∧ w ≠ u.val}).Connected :=
        (induce_iso_inter G C1 u).connected_iff.mp hnc_u
      have hC2'_conn : (G.induce {w : Fin n | w ∈ C2 ∧ w ≠ v1.val}).Connected :=
        (induce_iso_inter G C2 v1).connected_iff.mp hnc_v1
      have hC1'_sub : {w : Fin n | w ∈ C1 ∧ w ≠ u.val} ⊆ T := fun w ⟨hwC1, hwu⟩ =>
        ⟨hwu, fun hwv => hv0_nr (hwC1.2.trans (show Hxy.Reachable v0 ⟨w, hwC1.1⟩ from by
          have : (⟨w, hwC1.1⟩ : {v : Fin n // v ∈ Sxy}) = ⟨v1.val, v1.2.1⟩ := Subtype.ext hwv
          rw [this]; exact v1.2.2).symm)⟩
      have hC2'_sub : {w : Fin n | w ∈ C2 ∧ w ≠ v1.val} ⊆ T := fun w ⟨hwC2, hwv⟩ =>
        ⟨fun hwu => hv0_nr ((show Hxy.Reachable u0 ⟨w, hwC2.1⟩ from by
          have : (⟨w, hwC2.1⟩ : {v : Fin n // v ∈ Sxy}) = ⟨u.val, u.2.1⟩ := Subtype.ext hwu
          rw [this]; exact u.2.2).trans hwC2.2.symm), hwv⟩
      have hxy_T : (G.induce T).Reachable ⟨x, hxT⟩ ⟨y, hyT⟩ := by
        have h1 : (G.induce T).Adj ⟨x, hxT⟩ ⟨ax, hC1'_sub ⟨hax_C1, hax_ne⟩⟩ := hax_adj
        have h2 : (G.induce T).Reachable ⟨ax, hC1'_sub ⟨hax_C1, hax_ne⟩⟩
            ⟨ay, hC1'_sub ⟨hay_C1, hay_ne⟩⟩ :=
          induce_reachable_mono hC1'_sub (hC1'_conn ⟨ax, hax_C1, hax_ne⟩ ⟨ay, hay_C1, hay_ne⟩)
        have h3 : (G.induce T).Adj ⟨ay, hC1'_sub ⟨hay_C1, hay_ne⟩⟩ ⟨y, hyT⟩ := hay_adj.symm
        exact h1.reachable.trans (h2.trans h3.reachable)
      have hC2'_has_xy : ∃ b ∈ C2, b ≠ v1.val ∧ (G.Adj x b ∨ G.Adj y b) := by
        obtain ⟨b0, hb0_C2, hb0_ne⟩ : ∃ b0 : Fin n, b0 ∈ C2 ∧ b0 ≠ v1.val := by
          have ⟨a1, a2, hne12⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card {v : Fin n // v ∈ C2})
          by_cases h1 : a1.val = v1.val
          · exact ⟨a2.val, a2.2, fun h => hne12 (Subtype.ext (h1.trans h.symm))⟩
          · exact ⟨a1.val, a1.2, h1⟩
        have hnc_v1G : (G.induce {w : Fin n | w ≠ v1.val}).Connected := h2conn v1.val
        obtain ⟨p⟩ := hnc_v1G ⟨b0, hb0_ne⟩ ⟨x, v1.2.1.1.symm⟩
        have hhit : ∃ i, (p.getVert i).val ∉ C2 ∧ i ≤ p.length :=
          ⟨p.length, by rw [SimpleGraph.Walk.getVert_length]; intro h; exact h.1.1 rfl, le_rfl⟩
        let i0 := Nat.find hhit
        have hi0_spec : (p.getVert i0).val ∉ C2 ∧ i0 ≤ p.length := Nat.find_spec hhit
        have hi0_min : ∀ j < i0, (p.getVert j).val ∈ C2 := fun j hj => by
          by_contra hnC2; exact Nat.find_min hhit hj ⟨hnC2, by omega⟩
        have hi0_pos : 0 < i0 := by
          by_contra h0
          have h0' : i0 = 0 := by omega
          have := hi0_spec.1
          rw [h0', SimpleGraph.Walk.getVert_zero] at this
          exact this hb0_C2
        let b := (p.getVert (i0 - 1)).val
        let t := (p.getVert i0).val
        have hb_C2 : b ∈ C2 := hi0_min (i0 - 1) (by omega)
        have hb_ne : b ≠ v1.val := (p.getVert (i0 - 1)).2
        have hbt : G.Adj b t := by
          have := p.adj_getVert_succ (by omega : i0 - 1 < p.length)
          have hsucc : i0 - 1 + 1 = i0 := by omega
          rwa [hsucc] at this
        have ht_xy : t = x ∨ t = y := by
          by_contra hnotxy
          push Not at hnotxy
          have htS : t ∈ Sxy := hnotxy
          have hstep : Hxy.Adj ⟨b, hb_C2.1⟩ ⟨t, htS⟩ := hbt
          exact hi0_spec.1 ⟨htS, hb_C2.2.trans hstep.reachable⟩
        rcases ht_xy with htx | hty
        · exact ⟨b, hb_C2, hb_ne, Or.inl (htx ▸ hbt).symm⟩
        · exact ⟨b, hb_C2, hb_ne, Or.inr (hty ▸ hbt).symm⟩
      haveI : Nonempty {w : Fin n // w ∈ T} := ⟨⟨x, hxT⟩⟩
      refine SimpleGraph.Connected.mk fun a b => ?_
      have hreach_x : ∀ z : {w : Fin n // w ∈ T}, (G.induce T).Reachable z ⟨x, hxT⟩ := by
        intro ⟨z, hz_ne_u, hz_ne_v1⟩
        by_cases hzx : z = x
        · subst hzx; exact SimpleGraph.Reachable.refl _
        · by_cases hzy : z = y
          · subst hzy; exact hxy_T.symm
          · have hzS : z ∈ Sxy := ⟨hzx, hzy⟩
            by_cases hzC1 : z ∈ C1
            · have hr1 : (G.induce T).Reachable ⟨z, hz_ne_u, hz_ne_v1⟩
                  ⟨ax, hC1'_sub ⟨hax_C1, hax_ne⟩⟩ :=
                induce_reachable_mono hC1'_sub (hC1'_conn ⟨z, hzC1, hz_ne_u⟩ ⟨ax, hax_C1, hax_ne⟩)
              have hstep : (G.induce T).Adj ⟨ax, hC1'_sub ⟨hax_C1, hax_ne⟩⟩ ⟨x, hxT⟩ := hax_adj.symm
              exact hr1.trans hstep.reachable
            · by_cases hzC2 : z ∈ C2
              · rcases hC2'_has_xy with ⟨b, hbC2, hb_ne, hbadj⟩
                have hr1 : (G.induce T).Reachable ⟨z, hz_ne_u, hz_ne_v1⟩
                    ⟨b, hC2'_sub ⟨hbC2, hb_ne⟩⟩ :=
                  induce_reachable_mono hC2'_sub (hC2'_conn ⟨z, hzC2, hz_ne_v1⟩ ⟨b, hbC2, hb_ne⟩)
                rcases hbadj with hxb | hyb
                · exact hr1.trans (show (G.induce T).Adj ⟨b, hC2'_sub ⟨hbC2, hb_ne⟩⟩ ⟨x, hxT⟩ from hxb.symm).reachable
                · exact hr1.trans ((show (G.induce T).Adj ⟨b, hC2'_sub ⟨hbC2, hb_ne⟩⟩ ⟨y, hyT⟩ from hyb.symm).reachable.trans hxy_T.symm)
              · let D : Set (Fin n) := {w : Fin n | ∃ hw : w ∈ Sxy, Hxy.Reachable ⟨z, hzS⟩ ⟨w, hw⟩}
                have hD_conn : (G.induce D).Connected := comp_of_induce_connected G Sxy ⟨z, hzS⟩
                have hD_sub : D ⊆ T := by
                  rintro w ⟨_, hwr⟩
                  exact ⟨fun hwu => hzC1 ⟨hzS, u.2.2.trans (show Hxy.Reachable ⟨z, hzS⟩ ⟨u.val, u.2.1⟩ from by
                    have : (⟨u.val, u.2.1⟩ : {v : Fin n // v ∈ Sxy}) = ⟨w, ‹_›⟩ := Subtype.ext hwu.symm
                    rw [this]; exact hwr).symm⟩,
                    fun hwv => hzC2 ⟨hzS, v1.2.2.trans (show Hxy.Reachable ⟨z, hzS⟩ ⟨v1.val, v1.2.1⟩ from by
                    have : (⟨v1.val, v1.2.1⟩ : {v : Fin n // v ∈ Sxy}) = ⟨w, ‹_›⟩ := Subtype.ext hwv.symm
                    rw [this]; exact hwr).symm⟩⟩
                have hD_adj_x : ∃ d ∈ D, G.Adj x d := by
                  have hnc_y : (G.induce {w : Fin n | w ≠ y}).Connected := h2conn y
                  obtain ⟨p⟩ := hnc_y ⟨z, hzy⟩ ⟨x, hxy⟩
                  have hhit : ∃ i, (p.getVert i).val = x ∧ i ≤ p.length :=
                    ⟨p.length, by rw [SimpleGraph.Walk.getVert_length], le_rfl⟩
                  let i0 := Nat.find hhit
                  have hi0_spec : (p.getVert i0).val = x ∧ i0 ≤ p.length := Nat.find_spec hhit
                  have hi0_min : ∀ j < i0, (p.getVert j).val ≠ x := fun j hj hEq =>
                    Nat.find_min hhit hj ⟨hEq, by omega⟩
                  have hi0_pos : 0 < i0 := by
                    by_contra h0; have h0' : i0 = 0 := by omega
                    have := hi0_spec.1; rw [h0', SimpleGraph.Walk.getVert_zero] at this; exact hzx this
                  let d := (p.getVert (i0 - 1)).val
                  have hdS : d ∈ Sxy := ⟨hi0_min (i0 - 1) (by omega), (p.getVert (i0 - 1)).2⟩
                  have hd_adj : G.Adj d x := by
                    have := p.adj_getVert_succ (by omega : i0 - 1 < p.length)
                    have hsucc : i0 - 1 + 1 = i0 := by omega
                    rw [hsucc] at this
                    exact hi0_spec.1 ▸ this
                  have hd_r : Hxy.Reachable ⟨z, hzS⟩ ⟨d, hdS⟩ := by
                    have hwalk_j : ∀ j : ℕ, ∀ hj : j < i0,
                        Hxy.Reachable ⟨z, hzS⟩ ⟨(p.getVert j).val, ⟨hi0_min j hj, (p.getVert j).2⟩⟩ := by
                      intro j
                      induction j with
                      | zero =>
                        intro hj
                        have h0 : (p.getVert 0).val = z := congrArg Subtype.val (SimpleGraph.Walk.getVert_zero p)
                        have heq : (⟨(p.getVert 0).val, ⟨hi0_min 0 hj, (p.getVert 0).2⟩⟩ : {v : Fin n // v ∈ Sxy}) = ⟨z, hzS⟩ :=
                          Subtype.ext h0
                        rw [heq]
                      | succ j ihj =>
                        intro hj
                        have hjlt : j < i0 := by omega
                        have hstep : Hxy.Adj ⟨(p.getVert j).val, ⟨hi0_min j hjlt, (p.getVert j).2⟩⟩
                            ⟨(p.getVert (j + 1)).val, ⟨hi0_min (j + 1) hj, (p.getVert (j + 1)).2⟩⟩ :=
                          p.adj_getVert_succ (by omega)
                        exact (ihj hjlt).trans hstep.reachable
                    exact hwalk_j (i0 - 1) (by omega)
                  exact ⟨d, ⟨hdS, hd_r⟩, hd_adj.symm⟩
                rcases hD_adj_x with ⟨d, hdD, hxd⟩
                have hr1 : (G.induce T).Reachable ⟨z, hz_ne_u, hz_ne_v1⟩ ⟨d, hD_sub hdD⟩ :=
                  induce_reachable_mono hD_sub (hD_conn ⟨z, hzS, SimpleGraph.Reachable.refl _⟩ ⟨d, hdD⟩)
                exact hr1.trans (show (G.induce T).Adj ⟨d, hD_sub hdD⟩ ⟨x, hxT⟩ from hxd.symm).reachable
      exact (hreach_x a).trans (hreach_x b).symm
    have h1 := huniq_nbr w1 hnc1
    have h2 := huniq_nbr w2 hnc2
    obtain ⟨ax0, hax0_C1, hax0_adj⟩ := hC1_adj_xy x (Or.inl rfl)
    obtain ⟨ay0, hay0_C1, hay0_adj⟩ := hC1_adj_xy y (Or.inr rfl)
    have hpair_contra : ∀ (u : {v : Fin n // v ∈ C1}), isNonCut (G.induce C1) u →
        ¬ G.Adj x u.val → (∀ a ∈ C1, a ≠ u.val → ¬ G.Adj y a) → False := by
      intro u hnc_u hnxu hny
      have hxu_ne : x ≠ u.val := u.2.1.1.symm
      have hC1'_ne : ∃ a : Fin n, a ∈ C1 ∧ a ≠ u.val := by
        have ⟨a1, a2, hne12⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card {v : Fin n // v ∈ C1})
        by_cases h1' : a1.val = u.val
        · exact ⟨a2.val, a2.2, fun h => hne12 (Subtype.ext (h1'.trans h.symm))⟩
        · exact ⟨a1.val, a1.2, h1'⟩
      rcases hC1'_ne with ⟨a0, ha0_C1, ha0_ne⟩
      have ha0_Sxu : a0 ≠ x ∧ a0 ≠ u.val := ⟨ha0_C1.1.1, ha0_ne⟩
      let Sxu : Set (Fin n) := {w : Fin n | w ≠ x ∧ w ≠ u.val}
      let Hxu := G.induce Sxu
      let C1' : Set (Fin n) := {w : Fin n | w ∈ C1 ∧ w ≠ u.val}
      let D : Set (Fin n) := {w : Fin n | ∃ hw : w ∈ Sxu, Hxu.Reachable ⟨a0, ha0_Sxu⟩ ⟨w, hw⟩}
      have hD_sub : D ⊆ C1' := by
        rintro w ⟨hwS, hwr⟩
        obtain ⟨p⟩ := hwr
        have hstay2 : ∀ (s t : {v : Fin n // v ∈ Sxu}) (q : Hxu.Walk s t),
            s.val ∈ C1' → t.val ∈ C1' := by
          intro s t q
          induction q with
          | nil => exact id
          | @cons p1 p2 p3 hadj rest ih =>
            intro hp1
            apply ih
            have hp2_ne_y : p2.val ≠ y := by
              intro hEq
              have hadjG : G.Adj p1.val p2.val := hadj
              rw [hEq] at hadjG
              exact hny p1.val hp1.1 hp1.2 hadjG.symm
            have hp2_Sxy : p2.val ∈ Sxy := ⟨p2.2.1, hp2_ne_y⟩
            have hstep : Hxy.Adj ⟨p1.val, hp1.1.1⟩ ⟨p2.val, hp2_Sxy⟩ := hadj
            exact ⟨⟨hp2_Sxy, hp1.1.2.trans hstep.reachable⟩, p2.2.2⟩
        exact hstay2 ⟨a0, ha0_Sxu⟩ ⟨w, hwS⟩ p ⟨ha0_C1, ha0_ne⟩
      have hcard_lt : Fintype.card {w : Fin n // w ∈ D} < m0 := by
        have hle : Fintype.card {w : Fin n // w ∈ D} ≤ Fintype.card {w : Fin n // w ∈ C1'} :=
          Fintype.card_le_of_injective (fun (z : {w : Fin n // w ∈ D}) => (⟨z.val, hD_sub z.2⟩ : {w : Fin n // w ∈ C1'}))
            (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))
        have hlt : Fintype.card {w : Fin n // w ∈ C1'} < Fintype.card {w : Fin n // w ∈ C1} := by
          have hinj : Function.Injective (fun (z : {w : Fin n // w ∈ C1'}) => (⟨z.val, z.2.1⟩ : {w : Fin n // w ∈ C1})) :=
            fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h)
          have hnsurj : ¬ Function.Surjective (fun (z : {w : Fin n // w ∈ C1'}) => (⟨z.val, z.2.1⟩ : {w : Fin n // w ∈ C1})) := by
            intro hsurj
            obtain ⟨⟨w, _, hwu⟩, heq⟩ := hsurj u
            exact hwu (congrArg Subtype.val heq)
          exact Fintype.card_lt_of_injective_not_surjective _ hinj hnsurj
        rw [← hcard1]; exact lt_of_le_of_lt hle hlt
      have hge : m0 ≤ Fintype.card {w : Fin n // w ∈ D} :=
        hm0_min _ ⟨x, u.val, hxu_ne, hnxu, ⟨a0, ha0_Sxu⟩, rfl⟩
      omega
    rcases h1 with h1x | h1y
    · rcases h2 with h2x | h2y
      · have hax_eq1 : ax0 = w1.val := by by_contra h; exact h1x ax0 hax0_C1 h hax0_adj
        have hax_eq2 : ax0 = w2.val := by by_contra h; exact h2x ax0 hax0_C1 h hax0_adj
        exact hwne (Subtype.ext (hax_eq1.symm.trans hax_eq2))
      · have hnxw2 : ¬ G.Adj x w2.val := h1x w2.val w2.2 (fun h => hwne (Subtype.ext h.symm))
        exact hpair_contra w2 hnc2 hnxw2 h2y
    · rcases h2 with h2x | h2y
      · have hnxw1 : ¬ G.Adj x w1.val := h2x w1.val w1.2 (fun h => hwne (Subtype.ext h))
        exact hpair_contra w1 hnc1 hnxw1 h1y
      · have hay_eq1 : ay0 = w1.val := by by_contra h; exact h1y ay0 hay0_C1 h hay0_adj
        have hay_eq2 : ay0 = w2.val := by by_contra h; exact h2y ay0 hay0_C1 h hay0_adj
        exact hwne (Subtype.ext (hay_eq1.symm.trans hay_eq2))
  have hsub1 : Subsingleton {v : Fin n // v ∈ C1} :=
    Fintype.card_le_one_iff_subsingleton.mp (by
      have hcardC1 : Fintype.card {v : Fin n // v ∈ C1} = m0 := hcard1
      omega)
  refine ⟨u0.val, x, y, hxy, hnadj, ?_⟩
  ext w
  simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hadj
    by_contra hnotxy
    push Not at hnotxy
    have hwS : w ∈ Sxy := hnotxy
    have hstep : Hxy.Adj u0 ⟨w, hwS⟩ := hadj
    have hwC1 : w ∈ C1 := ⟨hwS, hstep.reachable⟩
    have heq := congrArg Subtype.val (hsub1.elim ⟨w, hwC1⟩ ⟨u0.val, u0.2, SimpleGraph.Reachable.refl _⟩)
    exact G.ne_of_adj hadj heq.symm
  · rintro (hEq | hEq)
    · subst w
      have hnc_y : (G.induce {v : Fin n | v ≠ y}).Connected := h2conn y
      obtain ⟨p⟩ := hnc_y ⟨u0.val, u0.2.2⟩ ⟨x, hxy⟩
      have hpos : 0 < p.length := by
        by_contra h0
        have hz : p.length = 0 := by omega
        have heq := SimpleGraph.Walk.eq_of_length_eq_zero hz
        exact u0.2.1 (congrArg Subtype.val heq)
      have hadj : G.Adj u0.val (p.getVert 1).val := by
        have h := p.adj_getVert_succ hpos
        rwa [SimpleGraph.Walk.getVert_zero] at h
      by_cases hbx : (p.getVert 1).val = x
      · rwa [hbx] at hadj
      · exfalso
        have hbS : (p.getVert 1).val ∈ Sxy := ⟨hbx, (p.getVert 1).2⟩
        have hstep : Hxy.Adj u0 ⟨(p.getVert 1).val, hbS⟩ := hadj
        have heq := congrArg Subtype.val (hsub1.elim ⟨(p.getVert 1).val, hbS, hstep.reachable⟩
          ⟨u0.val, u0.2, SimpleGraph.Reachable.refl _⟩)
        exact G.ne_of_adj hadj heq.symm
    · subst w
      have hnc_x : (G.induce {v : Fin n | v ≠ x}).Connected := h2conn x
      obtain ⟨p⟩ := hnc_x ⟨u0.val, u0.2.1⟩ ⟨y, hxy.symm⟩
      have hpos : 0 < p.length := by
        by_contra h0
        have hz : p.length = 0 := by omega
        have heq := SimpleGraph.Walk.eq_of_length_eq_zero hz
        exact u0.2.2 (congrArg Subtype.val heq)
      have hadj : G.Adj u0.val (p.getVert 1).val := by
        have h := p.adj_getVert_succ hpos
        rwa [SimpleGraph.Walk.getVert_zero] at h
      by_cases hby : (p.getVert 1).val = y
      · rwa [hby] at hadj
      · exfalso
        have hbS : (p.getVert 1).val ∈ Sxy := ⟨(p.getVert 1).2, hby⟩
        have hstep : Hxy.Adj u0 ⟨(p.getVert 1).val, hbS⟩ := hadj
        have heq := congrArg Subtype.val (hsub1.elim ⟨(p.getVert 1).val, hbS, hstep.reachable⟩
          ⟨u0.val, u0.2, SimpleGraph.Reachable.refl _⟩)
        exact G.ne_of_adj hadj heq.symm

open Classical in
private lemma path_of_at_most_two_nonCut : ∀ (m : ℕ), 2 ≤ m →
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (_hcard : Fintype.card V = m)
      (H : SimpleGraph V) (_hH : H.Connected) (x y : V) (_hxy : x ≠ y)
      (_hnc : ∀ u : V, isNonCut H u → u = x ∨ u = y),
      (H.neighborSet x).ncard = 1 ∧ (H.neighborSet y).ncard = 1 ∧
      ∀ u : V, u ≠ x → u ≠ y → (H.neighborSet u).ncard = 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm2 V _ _ hcard H hH x y hxy hnc
    by_cases hm_eq : m = 2
    · subst hm_eq
      have hall : ∀ u : V, u = x ∨ u = y := by
        intro u
        by_contra hnot
        push Not at hnot
        have h3 : 3 ≤ Fintype.card V := by
          have hsub : ({u, x, y} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
          rw [Finset.card_insert_of_notMem (by simp [hnot.1, hnot.2]),
            Finset.card_pair hxy] at hsub
          exact hsub
        omega
      have hadj : H.Adj x y := by
        obtain ⟨p⟩ := hH x y
        cases p with
        | nil => exact absurd rfl hxy
        | @cons _ b _ hab _ =>
          rcases hall b with rfl | rfl
          · exact absurd rfl (H.ne_of_adj hab)
          · exact hab
      have hnx : H.neighborSet x = {y} := by
        ext u; simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
        constructor
        · intro h; rcases hall u with rfl | rfl
          · exact absurd rfl (H.ne_of_adj h)
          · rfl
        · rintro rfl; exact hadj
      have hny : H.neighborSet y = {x} := by
        ext u; simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
        constructor
        · intro h; rcases hall u with rfl | rfl
          · rfl
          · exact absurd rfl (H.ne_of_adj h)
        · rintro rfl; exact hadj.symm
      refine ⟨by rw [hnx, Set.ncard_singleton], by rw [hny, Set.ncard_singleton], fun u hux huy => ?_⟩
      exfalso; rcases hall u with rfl | rfl <;> contradiction
    · have hm3 : 3 ≤ m := by omega
      obtain ⟨w1, w2, hwne, hnc1, hnc2⟩ := exists_two_nonCut H hH (by omega)
      have hx_nc : isNonCut H x := by
        rcases hnc w1 hnc1 with rfl | rfl
        · exact hnc1
        · rcases hnc w2 hnc2 with rfl | rfl
          · exact hnc2
          · exact absurd rfl hwne
      let V' := ↑{v : V | v ≠ x}
      let H' := H.induce {v : V | v ≠ x}
      have hcard' : Fintype.card V' = m - 1 := by
        have h1 : Fintype.card {v : V // v = x} = 1 := Fintype.card_unique
        have h2 := Fintype.card_subtype_compl (fun v : V => v = x)
        rw [h1, hcard] at h2
        exact h2
      obtain ⟨z1, z2, hzne, hnc_z1, hnc_z2⟩ := exists_two_nonCut H' hx_nc (by rw [hcard']; omega)
      have hz_uniq : ∀ z : V', isNonCut H' z → z.val ≠ y →
          H.neighborSet x = {z.val} := by
        intro z hnc_z hzy
        have hcut_z : ¬ isNonCut H z.val := fun h => by
          rcases hnc z.val h with hEq | hEq
          · exact z.2 hEq
          · exact hzy hEq
        have hH'_conn : (H.induce {v : V | v ≠ x ∧ v ≠ z.val}).Connected :=
          (induce_iso_inter H {v : V | v ≠ x} z).connected_iff.mp hnc_z
        have hno_other : ∀ w : V, w ≠ x → w ≠ z.val → ¬ H.Adj x w := by
          intro w hwx hwz hadj
          apply hcut_z
          let Tz : Set V := {v : V | v ≠ z.val}
          haveI : Nonempty {v : V // v ∈ Tz} := ⟨⟨x, z.2.symm⟩⟩
          refine SimpleGraph.Connected.mk fun a b => ?_
          have hreach_x : ∀ t : {v : V // v ∈ Tz}, (H.induce Tz).Reachable t ⟨x, z.2.symm⟩ := by
            intro ⟨t, htz⟩
            by_cases htx : t = x
            · subst htx; exact SimpleGraph.Reachable.refl _
            · have hsub : {v : V | v ≠ x ∧ v ≠ z.val} ⊆ Tz := fun v hv => hv.2
              have hr1 : (H.induce Tz).Reachable ⟨t, htz⟩ ⟨w, hwz⟩ :=
                induce_reachable_mono hsub (hH'_conn ⟨t, htx, htz⟩ ⟨w, hwx, hwz⟩)
              exact hr1.trans (show (H.induce Tz).Adj ⟨w, hwz⟩ ⟨x, z.2.symm⟩ from hadj.symm).reachable
          exact (hreach_x a).trans (hreach_x b).symm
        have hx_pos : ∃ w : V, H.Adj x w := by
          obtain ⟨p⟩ := hH x y
          cases p with
          | nil => exact absurd rfl hxy
          | @cons _ w _ hadj _ => exact ⟨w, hadj⟩
        rcases hx_pos with ⟨w0, hw0⟩
        have hw0_eq : w0 = z.val := by
          by_contra hne
          exact hno_other w0 (H.ne_of_adj hw0).symm hne hw0
        ext w
        simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
        constructor
        · intro hadj
          by_contra hne
          exact hno_other w (H.ne_of_adj hadj).symm hne hadj
        · rintro rfl; exact hw0_eq ▸ hw0
      obtain ⟨z0, hz0_nc, hz0_ne_y⟩ : ∃ z0 : V', isNonCut H' z0 ∧ z0.val ≠ y := by
        by_cases h1 : z1.val = y
        · exact ⟨z2, hnc_z2, fun h2 => hzne (Subtype.ext (h1.trans h2.symm))⟩
        · exact ⟨z1, hnc_z1, h1⟩
      have hnx : H.neighborSet x = {z0.val} := hz_uniq z0 hz0_nc hz0_ne_y
      have hnc' : ∀ u : V', isNonCut H' u → u = z0 ∨ u = ⟨y, hxy.symm⟩ := by
        intro u hnc_u
        by_cases huy : u.val = y
        · exact Or.inr (Subtype.ext huy)
        · left
          have h1 := hz_uniq u hnc_u huy
          have hEq : ({u.val} : Set V) = {z0.val} := h1.symm.trans hnx
          exact Subtype.ext (Set.singleton_eq_singleton_iff.mp hEq)
      have hih := ih (m - 1) (by omega) (by omega) hcard' H' hx_nc z0 ⟨y, hxy.symm⟩
        (fun h => hz0_ne_y (congrArg Subtype.val h)) hnc'
      rcases hih with ⟨hdeg_z0', hdeg_y', hdeg_other'⟩
      have hdeg_map : ∀ v : V', (H.neighborSet v.val).ncard =
          (H'.neighborSet v).ncard + (if H.Adj x v.val then 1 else 0) := by
        intro v
        have hset : H.neighborSet v.val =
            (Subtype.val '' H'.neighborSet v) ∪ (if H.Adj x v.val then {x} else ∅) := by
          ext w
          constructor
          · intro hw
            by_cases hwx : w = x
            · subst hwx; right; simp [hw.symm]
            · left; exact ⟨⟨w, hwx⟩, hw, rfl⟩
          · rintro (⟨⟨w', hw'⟩, hadj, rfl⟩ | h2)
            · exact hadj
            · by_cases hxv : H.Adj x v.val
              · simp only [hxv, ite_true, Set.mem_singleton_iff] at h2; subst h2; exact hxv.symm
              · simp [hxv] at h2
        rw [hset, Set.ncard_union_eq]
        · rw [Set.ncard_image_of_injective _ Subtype.val_injective]
          by_cases hxv : H.Adj x v.val <;> simp [hxv]
        · rw [Set.disjoint_left]
          rintro w ⟨⟨w', hw'⟩, _, rfl⟩ h2
          by_cases hxv : H.Adj x v.val
          · simp only [hxv, ite_true, Set.mem_singleton_iff] at h2; exact hw' h2
          · simp only [hxv, ite_false, Set.mem_empty_iff_false] at h2

      refine ⟨by rw [hnx, Set.ncard_singleton], ?_, ?_⟩
      · have hny_no_x : ¬ H.Adj x y := by
          intro hadj
          have hmem : y ∈ H.neighborSet x := hadj
          rw [hnx, Set.mem_singleton_iff] at hmem
          exact hz0_ne_y hmem.symm
        have := hdeg_map ⟨y, hxy.symm⟩
        simp only [hny_no_x, ite_false, add_zero] at this
        omega
      · intro u hux huy
        have := hdeg_map ⟨u, hux⟩
        by_cases huz : u = z0.val
        · subst huz
          have hxz : H.Adj x z0.val := by
            show z0.val ∈ H.neighborSet x; rw [hnx]; exact Set.mem_singleton _
          have hxz' : H.Adj x z0.val := hxz
          rw [if_pos hxz'] at this
          change (H.neighborSet z0.val).ncard = (H'.neighborSet z0).ncard + 1 at this
          omega
        · have hnxu : ¬ H.Adj x u := by
            intro hadj
            have hmem : u ∈ H.neighborSet x := hadj
            rw [hnx, Set.mem_singleton_iff] at hmem
            exact huz hmem
          have hother := hdeg_other' ⟨u, hux⟩ (fun h => huz (congrArg Subtype.val h))
            (fun h => huy (congrArg Subtype.val h))
          simp only [hnxu, ite_false, add_zero] at this
          omega

open Classical in
private lemma nonadj_pair_disconnects_imp_cycle {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n))
    (hG : G.Connected) (hnotcomp : ¬ weissComplete G)
    (hcut : ∀ x y : Fin n, x ≠ y → ¬ G.Adj x y → ¬ (G.induce {v : Fin n | v ≠ x ∧ v ≠ y}).Connected) :
    weissCycle G := by
  have h2conn : ∀ c : Fin n, isNonCut G c := two_connected_of_nonadj_cut hn G hG hcut
  obtain ⟨z, x, y, hxy, hnadj, hnz⟩ := exists_deg_two_of_nonadj_cut hn G hG hnotcomp hcut
  have hzx : G.Adj z x := by show x ∈ G.neighborSet z; rw [hnz]; simp
  have hzy : G.Adj z y := by show y ∈ G.neighborSet z; rw [hnz]; simp
  have hxz_ne : x ≠ z := (G.ne_of_adj hzx).symm
  have hyz_ne : y ≠ z := (G.ne_of_adj hzy).symm
  let H := G.induce {v : Fin n | v ≠ z}
  have hH_conn : H.Connected := h2conn z
  have hcardH : Fintype.card {v : Fin n // v ≠ z} = n - 1 := by
    have h1 : Fintype.card {v : Fin n // v = z} = 1 := Fintype.card_unique
    have h2 := Fintype.card_subtype_compl (fun v : Fin n => v = z)
    rw [h1, Fintype.card_fin] at h2
    exact h2
  have hncH : ∀ u : {v : Fin n // v ≠ z}, isNonCut H u →
      u = ⟨x, hxz_ne⟩ ∨ u = ⟨y, hyz_ne⟩ := by
    intro u hnc_u
    by_contra hnot
    push Not at hnot
    have hnu : ¬ G.Adj z u.val := by
      intro hadj
      have hmem : u.val ∈ G.neighborSet z := hadj
      rw [hnz, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h1 | h2
      · exact hnot.1 (Subtype.ext h1)
      · exact hnot.2 (Subtype.ext h2)
    have hconn_zu : (G.induce {v : Fin n | v ≠ z ∧ v ≠ u.val}).Connected :=
      (induce_iso_inter G {v : Fin n | v ≠ z} u).connected_iff.mp hnc_u
    exact hcut z u.val u.2.symm hnu hconn_zu
  obtain ⟨hdx, hdy, hdo⟩ := path_of_at_most_two_nonCut (n - 1) (by omega) hcardH H hH_conn
    ⟨x, hxz_ne⟩ ⟨y, hyz_ne⟩ (fun h => hxy (congrArg Subtype.val h)) hncH
  refine ⟨hn, hG, fun v => ?_⟩
  by_cases hvz : v = z
  · subst hvz; rw [hnz, Set.ncard_pair hxy]
  · have hset : G.neighborSet v =
        (Subtype.val '' H.neighborSet ⟨v, hvz⟩) ∪ (if G.Adj z v then {z} else ∅) := by
      ext w
      constructor
      · intro hw
        by_cases hwz : w = z
        · subst hwz; right; simp [hw.symm]
        · left; exact ⟨⟨w, hwz⟩, hw, rfl⟩
      · rintro (⟨⟨w', hw'⟩, hadj, rfl⟩ | h2)
        · exact hadj
        · by_cases hzv : G.Adj z v
          · simp only [hzv, ite_true, Set.mem_singleton_iff] at h2; subst h2; exact hzv.symm
          · simp [hzv] at h2
    have hcard_v : (G.neighborSet v).ncard =
        (H.neighborSet ⟨v, hvz⟩).ncard + (if G.Adj z v then 1 else 0) := by
      rw [hset, Set.ncard_union_eq]
      · rw [Set.ncard_image_of_injective _ Subtype.val_injective]
        by_cases hzv : G.Adj z v <;> simp [hzv]
      · rw [Set.disjoint_left]
        rintro w ⟨⟨w', hw'⟩, _, rfl⟩ h2
        by_cases hzv : G.Adj z v
        · simp only [hzv, ite_true, Set.mem_singleton_iff] at h2; exact hw' h2
        · simp only [hzv, ite_false, Set.mem_empty_iff_false] at h2

    rw [hcard_v]
    by_cases hvx : v = x
    · subst hvx; simp [hzx, hdx]
    · by_cases hvy : v = y
      · subst hvy; simp [hzy, hdy]
      · have hnzv : ¬ G.Adj z v := by
          intro hadj
          have hmem : v ∈ G.neighborSet z := hadj
          rw [hnz, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
          rcases hmem with rfl | rfl <;> contradiction
        have hdo' := hdo ⟨v, hvz⟩ (fun h => hvx (congrArg Subtype.val h))
          (fun h => hvy (congrArg Subtype.val h))
        simp [hnzv, hdo']

private def cycleGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ ((a.val + 1) % n = b.val ∨ (b.val + 1) % n = a.val)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma cycleGraph_connected {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).Connected := by
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  have hreach0 : ∀ k : ℕ, ∀ hk : k < n, (cycleGraph n).Reachable ⟨0, by omega⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have hstep : (cycleGraph n).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ :=
        ⟨fun h => by have := congrArg Fin.val h; simp at this, Or.inl (Nat.mod_eq_of_lt hk)⟩
      exact (ih (by omega)).trans hstep.reachable
  exact (hreach0 a.val a.isLt).symm.trans (hreach0 b.val b.isLt)

private def cycleGraph_rot {n : ℕ} (hn : 3 ≤ n) (c : ℕ) : cycleGraph n ≃g cycleGraph n where
  toFun a := ⟨(a.val + c) % n, Nat.mod_lt _ (by omega)⟩
  invFun a := ⟨(a.val + (n - c % n)) % n, Nat.mod_lt _ (by omega)⟩
  left_inv a := by
    ext; dsimp; rw [Nat.mod_add_mod]
    have hc : c % n < n := Nat.mod_lt c (by omega)
    have h1 : (a.val + c + (n - c % n)) % n = (a.val + (c % n + (n - c % n))) % n := by
      rw [Nat.add_mod (a.val + c), Nat.add_mod a.val c]
      conv_rhs => rw [Nat.add_mod a.val, Nat.add_mod (c % n)]
      simp [Nat.add_assoc, Nat.mod_mod]
    rw [h1, Nat.add_sub_of_le (le_of_lt hc), Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
  right_inv a := by
    ext; dsimp; rw [Nat.mod_add_mod]
    have hc : c % n < n := Nat.mod_lt c (by omega)
    have h1 : (a.val + (n - c % n) + c) % n = (a.val + ((n - c % n) + c % n)) % n := by
      rw [Nat.add_mod (a.val + (n - c % n)), Nat.add_mod a.val (n - c % n)]
      conv_rhs => rw [Nat.add_mod a.val, Nat.add_mod (n - c % n)]
      simp [Nat.add_assoc, Nat.mod_mod]
    rw [h1, Nat.sub_add_cancel (le_of_lt hc), Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
  map_rel_iff' := by
    intro a b
    have hstep : ∀ u v : Fin n, ((u.val + c) % n + 1) % n = (v.val + c) % n ↔ (u.val + 1) % n = v.val := by
      intro u v
      constructor
      · intro h
        have h1 : (u.val + 1 + c) % n = (v.val + c) % n := by
          have : ((u.val + c) % n + 1) % n = (u.val + 1 + c) % n := by
            rw [Nat.add_mod ((u.val + c) % n), Nat.mod_mod, ← Nat.add_mod]
            congr 1; omega
          rw [← this]; exact h
        have h2 : ((u.val + 1 + c) % n + (n - c % n)) % n = ((v.val + c) % n + (n - c % n)) % n := by
          rw [h1]
        have hcancel : ∀ x : ℕ, ((x + c) % n + (n - c % n)) % n = x % n := by
          intro x
          have hc : c % n < n := Nat.mod_lt c (by omega)
          rw [Nat.add_mod ((x + c) % n), Nat.mod_mod, ← Nat.add_mod]
          have : (x + c + (n - c % n)) % n = (x + (c % n + (n - c % n))) % n := by
            rw [Nat.add_mod (x + c), Nat.add_mod x c]
            conv_rhs => rw [Nat.add_mod x, Nat.add_mod (c % n)]
            simp [Nat.add_assoc, Nat.mod_mod]
          rw [this, Nat.add_sub_of_le (le_of_lt hc), Nat.add_mod_right]
        rw [hcancel, hcancel, Nat.mod_eq_of_lt v.isLt] at h2
        exact h2
      · intro h
        have h1 : ((u.val + c) % n + 1) % n = ((u.val + 1) % n + c) % n := by
          rw [Nat.add_mod ((u.val + c) % n), Nat.mod_mod, ← Nat.add_mod]
          conv_rhs => rw [Nat.add_mod ((u.val + 1) % n), Nat.mod_mod, ← Nat.add_mod]
          congr 1; omega
        rw [h1, h]
    have hne_iff : (⟨(a.val + c) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ≠ ⟨(b.val + c) % n, Nat.mod_lt _ (by omega)⟩ ↔ a ≠ b := by
      constructor <;> intro h heq
      · exact h (by subst heq; rfl)
      · apply h; ext
        have hval : (a.val + c) % n = (b.val + c) % n := congrArg Fin.val heq
        have h1 : ((a.val + c) % n + (n - c % n)) % n = ((b.val + c) % n + (n - c % n)) % n := by
          rw [hval]
        have hcancel : ∀ x : Fin n, ((x.val + c) % n + (n - c % n)) % n = x.val := by
          intro x
          have hc : c % n < n := Nat.mod_lt c (by omega)
          rw [Nat.add_mod ((x.val + c) % n), Nat.mod_mod, ← Nat.add_mod]
          have : (x.val + c + (n - c % n)) % n = (x.val + (c % n + (n - c % n))) % n := by
            rw [Nat.add_mod (x.val + c), Nat.add_mod x.val c]
            conv_rhs => rw [Nat.add_mod x.val, Nat.add_mod (c % n)]
            simp [Nat.add_assoc, Nat.mod_mod]
          rw [this, Nat.add_sub_of_le (le_of_lt hc), Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
        rw [hcancel, hcancel] at h1; exact h1
    show (⟨(a.val + c) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ≠ ⟨(b.val + c) % n, Nat.mod_lt _ (by omega)⟩ ∧
        (((a.val + c) % n + 1) % n = (b.val + c) % n ∨ ((b.val + c) % n + 1) % n = (a.val + c) % n) ↔
      a ≠ b ∧ ((a.val + 1) % n = b.val ∨ (b.val + 1) % n = a.val)
    rw [hne_iff, hstep a b, hstep b a]

private def cycleGraph_refl {n : ℕ} (hn : 3 ≤ n) : cycleGraph n ≃g cycleGraph n where
  toFun a := ⟨(n - a.val) % n, Nat.mod_lt _ (by omega)⟩
  invFun a := ⟨(n - a.val) % n, Nat.mod_lt _ (by omega)⟩
  left_inv a := by
    ext; dsimp
    by_cases h0 : a.val = 0
    · simp [h0]
    · have hlt : n - a.val < n := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have hsub : n - (n - a.val) = a.val := by omega
      rw [hsub, Nat.mod_eq_of_lt a.isLt]
  right_inv a := by
    ext; dsimp
    by_cases h0 : a.val = 0
    · simp [h0]
    · have hlt : n - a.val < n := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have hsub : n - (n - a.val) = a.val := by omega
      rw [hsub, Nat.mod_eq_of_lt a.isLt]
  map_rel_iff' := by
    intro a b
    have hstep : ∀ u v : Fin n, ((n - u.val) % n + 1) % n = (n - v.val) % n ↔ (v.val + 1) % n = u.val := by
      intro u v
      by_cases hu : u.val = 0 <;> by_cases hv : v.val = 0
      · simp [hu, hv, Nat.mod_eq_of_lt (by omega : 1 < n)]
      · have hv_lt : n - v.val < n := by omega
        simp only [hu, hv, Nat.sub_zero, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : 1 < n),
          Nat.mod_eq_of_lt hv_lt]
        constructor <;> intro h
        · have : v.val = n - 1 := by omega
          rw [this, Nat.sub_add_cancel (by omega), Nat.mod_self]
        · have : v.val + 1 = n := by
            by_cases hlt : v.val + 1 < n
            · rw [Nat.mod_eq_of_lt hlt] at h; omega
            · omega
          omega
      · have hu_lt : n - u.val < n := by omega
        simp only [hu, hv, Nat.sub_zero, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : 1 < n),
          Nat.mod_eq_of_lt hu_lt]
        constructor <;> intro h
        · have : n - u.val + 1 = n := by
            by_cases hlt : n - u.val + 1 < n
            · rw [Nat.mod_eq_of_lt hlt] at h; omega
            · omega
          omega
        · rw [← h]
          have : n - 1 + 1 = n := by omega
          rw [this, Nat.mod_self]
      · have hu_lt : n - u.val < n := by omega
        have hv_lt : n - v.val < n := by omega
        rw [Nat.mod_eq_of_lt hu_lt, Nat.mod_eq_of_lt hv_lt]
        constructor <;> intro h
        · have hlt : n - u.val + 1 < n := by
            by_contra hge
            have heq : n - u.val + 1 = n := by omega
            rw [heq, Nat.mod_self] at h; omega
          rw [Nat.mod_eq_of_lt hlt] at h
          have : v.val + 1 = u.val := by omega
          rw [this, Nat.mod_eq_of_lt u.isLt]
        · have hlt : v.val + 1 < n := by
            by_contra hge
            have heq : v.val + 1 = n := by omega
            rw [heq, Nat.mod_self] at h; omega
          rw [Nat.mod_eq_of_lt hlt] at h
          have : n - u.val + 1 = n - v.val := by omega
          rw [this, Nat.mod_eq_of_lt hv_lt]
    have hne_iff : (⟨(n - a.val) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ≠ ⟨(n - b.val) % n, Nat.mod_lt _ (by omega)⟩ ↔ a ≠ b := by
      constructor <;> intro h heq
      · exact h (by subst heq; rfl)
      · apply h; ext
        have hval := congrArg Fin.val heq
        dsimp at hval
        by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
        · omega
        · rw [ha, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega : n - b.val < n)] at hval; omega
        · rw [hb, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega : n - a.val < n)] at hval; omega
        · rw [Nat.mod_eq_of_lt (by omega : n - a.val < n), Nat.mod_eq_of_lt (by omega : n - b.val < n)] at hval; omega
    show (⟨(n - a.val) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ≠ ⟨(n - b.val) % n, Nat.mod_lt _ (by omega)⟩ ∧
        (((n - a.val) % n + 1) % n = (n - b.val) % n ∨ ((n - b.val) % n + 1) % n = (n - a.val) % n) ↔
      a ≠ b ∧ ((a.val + 1) % n = b.val ∨ (b.val + 1) % n = a.val)
    rw [hne_iff, hstep a b, hstep b a, or_comm]

open Classical in
private lemma exists_iso_cycleGraph {n : ℕ} (G : SimpleGraph (Fin n)) (hcyc : weissCycle G) :
    Nonempty (cycleGraph n ≃g G) := by
  rcases hcyc with ⟨hn, hG, hdeg⟩
  have hother : ∀ u prev : Fin n, G.Adj u prev → ∃ w : Fin n, G.Adj u w ∧ w ≠ prev := by
    intro u prev hadj
    by_contra hnot
    push Not at hnot
    have hsub : G.neighborSet u ⊆ {prev} := fun w hw => by
      by_contra hne; exact hne (hnot w hw)
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [hdeg u, Set.ncard_singleton] at hle
    omega
  have huniq_other : ∀ u a b w : Fin n, G.Adj u a → G.Adj u b → a ≠ b → G.Adj u w → w = a ∨ w = b := by
    intro u a b w ha hb hab hw
    by_contra hnot
    push Not at hnot
    have hsub : {a, b, w} ⊆ G.neighborSet u := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hcard3 : ({a, b, w} : Set (Fin n)).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [hab, Ne.symm hnot.1]),
        Set.ncard_pair (Ne.symm hnot.2)]
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [hcard3, hdeg u] at hle
    omega
  let v0 : Fin n := ⟨0, by omega⟩
  have hv0_pos : 0 < (G.neighborSet v0).ncard := by rw [hdeg v0]; omega
  obtain ⟨v1, hv1⟩ := (Set.ncard_pos (Set.toFinite _)).mp hv0_pos
  let step : {p : Fin n × Fin n // G.Adj p.1 p.2} → {p : Fin n × Fin n // G.Adj p.1 p.2} :=
    fun ⟨⟨a, b⟩, hab⟩ =>
      let w := Classical.choose (hother b a hab.symm)
      ⟨⟨b, w⟩, (Classical.choose_spec (hother b a hab.symm)).1⟩
  let seq : ℕ → {p : Fin n × Fin n // G.Adj p.1 p.2} := fun k => Nat.rec ⟨⟨v0, v1⟩, hv1⟩ (fun _ cur => step cur) k
  let f : ℕ → Fin n := fun k => (seq k).1.1
  have hf_succ : ∀ k : ℕ, (seq k).1.2 = f (k + 1) := fun _ => rfl
  have hf_adj : ∀ k : ℕ, G.Adj (f k) (f (k + 1)) := fun k => (seq k).2
  have hf_ne2 : ∀ k : ℕ, f (k + 2) ≠ f k := by
    intro k
    exact (Classical.choose_spec (hother (seq k).1.2 (seq k).1.1 (seq k).2.symm)).2
  have hex_rep : ∃ m : ℕ, 0 < m ∧ ∃ j < m, f m = f j := by
    have hnotinj : ¬ Function.Injective (fun i : Fin (n + 1) => f i.val) := by
      intro hinj
      have hle := Fintype.card_le_of_injective _ hinj
      simp at hle
    unfold Function.Injective at hnotinj
    push Not at hnotinj
    rcases hnotinj with ⟨i1, i2, heq, hne⟩
    have hne_val : i1.val ≠ i2.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · exact ⟨i2.val, by omega, i1.val, hlt, heq.symm⟩
    · exact ⟨i1.val, by omega, i2.val, hgt, heq⟩
  let m := Nat.find hex_rep
  have hm_spec : 0 < m ∧ ∃ j < m, f m = f j := Nat.find_spec hex_rep
  have hm_min : ∀ k < m, 0 < k → ∀ j < k, f k ≠ f j := by
    intro k hk hpos j hj hEq
    exact Nat.find_min hex_rep hk ⟨hpos, j, hj, hEq⟩
  have hm_inj : ∀ i j : ℕ, i < m → j < m → f i = f j → i = j := by
    intro i j hi hj hEq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hm_min j hj (by omega) i hlt hEq.symm
    · exact hm_min i hi (by omega) j hgt hEq
  have hfm_eq0 : f m = f 0 := by
    rcases hm_spec.2 with ⟨j, hj, hEq⟩
    by_cases hj0 : j = 0
    · exact hj0 ▸ hEq
    · exfalso
      have hadj1 : G.Adj (f j) (f (j - 1)) := by
        have h1 := hf_adj (j - 1); rw [Nat.sub_add_cancel (by omega)] at h1; exact h1.symm
      have hadj2 : G.Adj (f j) (f (j + 1)) := hf_adj j
      have hne12 : f (j - 1) ≠ f (j + 1) := by
        have h1 := hf_ne2 (j - 1); have hs : j - 1 + 2 = j + 1 := by omega
        rw [hs] at h1; exact h1.symm
      have hadj3 : G.Adj (f j) (f (m - 1)) := by
        rw [← hEq]; have h1 := hf_adj (m - 1); rw [Nat.sub_add_cancel (by omega)] at h1; exact h1.symm
      rcases huniq_other (f j) (f (j - 1)) (f (j + 1)) (f (m - 1)) hadj1 hadj2 hne12 hadj3 with h1 | h2
      · have := hm_inj (m - 1) (j - 1) (by omega) (by omega) h1; omega
      · by_cases hlt : j + 1 < m
        · have := hm_inj (m - 1) (j + 1) (by omega) hlt h2
          have hm2 : m = j + 2 := by omega
          have := hf_ne2 j; rw [← hm2] at this; exact this hEq
        · have hm1 : m = j + 1 := by omega
          have hloop := hf_adj j; rw [← hm1, hEq] at hloop; exact G.loopless.irrefl _ hloop
  have hm_ge3 : 3 ≤ m := by
    by_contra hlt
    have h1 : m ≠ 1 := by
      intro hm1; have h0 := hf_adj 0; rw [show (0 + 1 : ℕ) = m by omega, hfm_eq0] at h0; exact G.loopless.irrefl _ h0
    have h2 : m ≠ 2 := by
      intro hm2; have h0 := hf_ne2 0; rw [show (0 + 2 : ℕ) = m by omega] at h0; exact h0 hfm_eq0
    omega
  let S : Set (Fin n) := {v : Fin n | ∃ j < m, f j = v}
  have hS_closed : ∀ u ∈ S, ∀ w : Fin n, G.Adj u w → w ∈ S := by
    rintro u ⟨j, hj, rfl⟩ w hw
    by_cases hj0 : j = 0
    · subst hj0
      have ha1 : G.Adj (f 0) (f 1) := hf_adj 0
      have ha2 : G.Adj (f 0) (f (m - 1)) := by
        rw [← hfm_eq0]; have h1 := hf_adj (m - 1); rw [Nat.sub_add_cancel (by omega)] at h1; exact h1.symm
      have hne12 : f 1 ≠ f (m - 1) := fun h => by
        have := hm_inj 1 (m - 1) (by omega) (by omega) h; omega
      rcases huniq_other (f 0) (f 1) (f (m - 1)) w ha1 ha2 hne12 hw with rfl | rfl
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨m - 1, by omega, rfl⟩
    · have ha1 : G.Adj (f j) (f (j - 1)) := by
        have h1 := hf_adj (j - 1); rw [Nat.sub_add_cancel (by omega)] at h1; exact h1.symm
      have ha2 : G.Adj (f j) (f (j + 1)) := hf_adj j
      have hne12 : f (j - 1) ≠ f (j + 1) := by
        have h1 := hf_ne2 (j - 1); have hs : j - 1 + 2 = j + 1 := by omega
        rw [hs] at h1; exact h1.symm
      rcases huniq_other (f j) (f (j - 1)) (f (j + 1)) w ha1 ha2 hne12 hw with rfl | rfl
      · exact ⟨j - 1, by omega, rfl⟩
      · by_cases hlt : j + 1 < m
        · exact ⟨j + 1, hlt, rfl⟩
        · have heq : j + 1 = m := by omega
          exact ⟨0, by omega, by rw [← hfm_eq0, heq]⟩
  have hS_all : ∀ v : Fin n, v ∈ S := by
    intro v
    obtain ⟨p⟩ := hG (f 0) v
    have hstay : ∀ (a b : Fin n) (q : G.Walk a b), a ∈ S → b ∈ S := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons p1 p2 p3 hadj _ ih => intro hp1; exact ih (hS_closed p1 hp1 p2 hadj)
    exact hstay (f 0) v p ⟨0, by omega, rfl⟩
  have hm_eq_n : m = n := by
    have hinj : Function.Injective (fun i : Fin m => f i.val) := fun i j h =>
      Fin.ext (hm_inj i.val j.val i.isLt j.isLt h)
    have hsurj : Function.Surjective (fun i : Fin m => f i.val) := fun v =>
      let ⟨j, hj, hfv⟩ := hS_all v; ⟨⟨j, hj⟩, hfv⟩
    have hcard := Fintype.card_of_bijective ⟨hinj, hsurj⟩
    simpa using hcard
  let e : Fin n ≃ Fin n := Equiv.ofBijective (fun i : Fin n => f i.val)
    ⟨fun i j h => Fin.ext (hm_inj i.val j.val (by omega) (by omega) h),
     fun v => let ⟨j, hj, hfv⟩ := hS_all v; ⟨⟨j, by omega⟩, hfv⟩⟩
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro a b
  show G.Adj (f a.val) (f b.val) ↔ a ≠ b ∧ ((a.val + 1) % n = b.val ∨ (b.val + 1) % n = a.val)
  have hfwd : ∀ i j : Fin n, (i.val + 1) % n = j.val → G.Adj (f i.val) (f j.val) := by
    intro i j hij
    by_cases hlt : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at hij
      rw [← hij]; exact hf_adj i.val
    · have heq : i.val + 1 = n := by omega
      rw [heq, Nat.mod_self] at hij
      have hfm : f (i.val + 1) = f 0 := (congrArg f (heq.trans hm_eq_n.symm)).trans hfm_eq0
      rw [← hij, ← hfm]
      exact hf_adj i.val
  constructor
  · intro hadj
    let a_next : Fin n := ⟨(a.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    let a_prev : Fin n := ⟨(a.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
    have h1 : G.Adj (f a.val) (f a_next.val) := hfwd a a_next rfl
    have h2 : G.Adj (f a.val) (f a_prev.val) := (hfwd a_prev a (by
      dsimp [a_prev]
      by_cases h0 : a.val = 0
      · simp [h0]; rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      · have hlt : a.val + n - 1 = n + (a.val - 1) := by omega
        rw [hlt, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : a.val - 1 < n)]
        have : a.val - 1 + 1 = a.val := by omega
        rw [this, Nat.mod_eq_of_lt a.isLt])).symm
    have hne : f a_next.val ≠ f a_prev.val := by
      intro h
      have heq := hm_inj a_next.val a_prev.val (by omega) (by omega) h
      dsimp [a_next, a_prev] at heq
      by_cases h0 : a.val = 0
      · simp [h0, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : n - 1 < n)] at heq; omega
      · by_cases hlast : a.val + 1 = n
        · have h1' : (a.val + 1) % n = 0 := by rw [hlast, Nat.mod_self]
          have h2' : (a.val + n - 1) % n = a.val - 1 := by
            have : a.val + n - 1 = n + (a.val - 1) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [h1', h2'] at heq; omega
        · have h1' : (a.val + 1) % n = a.val + 1 := Nat.mod_eq_of_lt (by omega)
          have h2' : (a.val + n - 1) % n = a.val - 1 := by
            have : a.val + n - 1 = n + (a.val - 1) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [h1', h2'] at heq; omega
    refine ⟨fun h => G.loopless.irrefl _ (h ▸ hadj), ?_⟩
    rcases huniq_other (f a.val) (f a_next.val) (f a_prev.val) (f b.val) h1 h2 hne hadj with hb1 | hb2
    · left; exact (hm_inj b.val a_next.val (by omega) (by omega) hb1).symm
    · right
      have hb_eq := hm_inj b.val a_prev.val (by omega) (by omega) hb2
      rw [hb_eq]; dsimp [a_prev]
      by_cases h0 : a.val = 0
      · simp [h0]; rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      · have hlt : a.val + n - 1 = n + (a.val - 1) := by omega
        rw [hlt, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : a.val - 1 < n)]
        have : a.val - 1 + 1 = a.val := by omega
        rw [this, Nat.mod_eq_of_lt a.isLt]
  · rintro ⟨_, h | h⟩
    · exact hfwd a b h
    · exact (hfwd b a h).symm

private lemma cycleGraph_discrete_ivt {n k : ℕ} (hn : 3 ≤ n) (p : Fin (k + 1) → Fin n)
    (hadj : ∀ i : Fin k, (cycleGraph n).Adj (p i.castSucc) (p i.succ))
    (hno0 : ∀ i : Fin (k + 1), (p i).val ≠ 0) :
    ∀ a b : Fin (k + 1), ∀ z : Fin n,
      min (p a).val (p b).val ≤ z.val → z.val ≤ max (p a).val (p b).val →
      ∃ i : Fin (k + 1), p i = z := by
  have hstep : ∀ i : Fin k, (p i.succ).val = (p i.castSucc).val + 1 ∨
      (p i.castSucc).val = (p i.succ).val + 1 := by
    intro i
    have h1 := hno0 i.castSucc
    have h2 := hno0 i.succ
    rcases (hadj i).2 with h | h
    · left
      by_cases hlt : (p i.castSucc).val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt] at h; exact h.symm
      · have heq : (p i.castSucc).val + 1 = n := by omega
        rw [heq, Nat.mod_self] at h; exact absurd h.symm h2
    · right
      by_cases hlt : (p i.succ).val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt] at h; exact h.symm
      · have heq : (p i.succ).val + 1 = n := by omega
        rw [heq, Nat.mod_self] at h; exact absurd h.symm h1
  have hdir : ∀ (a b : Fin (k + 1)), a.val ≤ b.val → ∀ z : Fin n,
      min (p a).val (p b).val ≤ z.val → z.val ≤ max (p a).val (p b).val →
      ∃ i : Fin (k + 1), p i = z := by
    intro a b hab
    obtain ⟨d, hd⟩ : ∃ d : ℕ, b.val = a.val + d := ⟨b.val - a.val, by omega⟩
    induction d generalizing b with
    | zero =>
      intro z hmin hmax
      have heq : b = a := Fin.ext (by omega)
      rw [heq] at hmin hmax
      simp only [min_self, max_self] at hmin hmax
      exact ⟨a, Fin.ext (by omega)⟩
    | succ d ih =>
      intro z hmin hmax
      let b' : Fin (k + 1) := ⟨a.val + d, by omega⟩
      have hb' : b'.val = a.val + d := rfl
      have hst := hstep ⟨a.val + d, by omega⟩
      have hc1 : (⟨a.val + d, by omega⟩ : Fin k).castSucc = b' := Fin.ext rfl
      have hc2 : (⟨a.val + d, by omega⟩ : Fin k).succ = b := Fin.ext (by dsimp; omega)
      rw [hc1, hc2] at hst
      by_cases hz : z.val = (p b).val
      · exact ⟨b, Fin.ext hz.symm⟩
      · exact ih b' (by omega) hb' z (by omega) (by omega)
  intro a b z hmin hmax
  rcases le_total a.val b.val with hab | hba
  · exact hdir a b hab z hmin hmax
  · exact hdir b a hba z (by rwa [min_comm]) (by rwa [max_comm])

private def firstHit1B {n τ : ℕ} (hn : 3 ≤ n) (x c : Fin n) (p : Fin (τ + 1) → Fin n) : Prop :=
  isWalk (cycleGraph n) x p ∧ p (Fin.last τ) = c ∧
  (∀ i : Fin τ, p i.castSucc ≠ ⟨1, by omega⟩ ∧ p i.castSucc ≠ ⟨n - 1, by omega⟩)

private lemma firstHit1B_no_zero {n τ : ℕ} (hn : 3 ≤ n) {x c : Fin n} {p : Fin (τ + 1) → Fin n}
    (hx : x.val ≠ 0) (hp : firstHit1B hn x c p) : ∀ i : Fin (τ + 1), (p i).val ≠ 0 := by
  intro i
  induction i using Fin.induction with
  | zero => rw [hp.1.1]; exact hx
  | succ i ih =>
    have hne1 : (p i.castSucc).val ≠ 1 := fun h => (hp.2.2 i).1 (Fin.ext h)
    have hneB : (p i.castSucc).val ≠ n - 1 := fun h => (hp.2.2 i).2 (Fin.ext h)
    have hadj := hp.1.2 i
    intro h0
    rcases hadj.2 with h | h
    · rw [h0] at h
      by_cases hlt : (p i.castSucc).val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt] at h; omega
      · have : (p i.castSucc).val = n - 1 := by omega
        exact hneB this
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : 1 < n)] at h
      exact hne1 h.symm

open Classical in
private lemma cycleGraph_weissLast_const {n : ℕ} (hn : 3 ≤ n) (x : Fin n) (hx : x ≠ ⟨0, by omega⟩) :
    weissLast (cycleGraph n) x ⟨0, by omega⟩ =
      weissLast (cycleGraph n) ⟨1, by omega⟩ ⟨0, by omega⟩ := by
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  let zB : Fin n := ⟨n - 1, by omega⟩
  have hz1B_ne : z1 ≠ zB := fun h => by have := congrArg Fin.val h; dsimp [z1, zB] at this; omega
  have hG : (cycleGraph n).Connected := cycleGraph_connected hn
  have hn2 : 2 ≤ n := by omega
  have hrefl : weissLast (cycleGraph n) zB z0 = weissLast (cycleGraph n) z1 z0 := by
    have h := weissLast_congr_iso (cycleGraph_refl hn) zB z0
    have h1 : cycleGraph_refl hn zB = z1 := by
      ext; dsimp [cycleGraph_refl, zB, z1]
      have : n - (n - 1) = 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    have h0 : cycleGraph_refl hn z0 = z0 := by ext; simp [cycleGraph_refl, z0]
    rw [h1, h0] at h
    exact h
  have hhit_sum : (∑' τ : ℕ, ∑ p : Fin (τ + 1) → Fin n,
      if firstHit1B hn x z1 p then walkWeight (cycleGraph n) p else 0) +
    (∑' τ : ℕ, ∑ p : Fin (τ + 1) → Fin n,
      if firstHit1B hn x zB p then walkWeight (cycleGraph n) p else 0) = 1 := by
    have hcomb : ∀ N : ℕ,
        ∑ p : Fin (N + 1) → Fin n,
          (if isWalk (cycleGraph n) x p ∧ ∃ i : Fin (N + 1), p i = z1 ∨ p i = zB
            then walkWeight (cycleGraph n) p else 0) =
        (∑ τ ∈ Finset.range (N + 1), ∑ p : Fin (τ + 1) → Fin n,
          if firstHit1B hn x z1 p then walkWeight (cycleGraph n) p else 0) +
        (∑ τ ∈ Finset.range (N + 1), ∑ p : Fin (τ + 1) → Fin n,
          if firstHit1B hn x zB p then walkWeight (cycleGraph n) p else 0) := by
      intro N
      rw [← Finset.sum_add_distrib]
      have huniq : ∀ p : Fin (N + 1) → Fin n,
          (isWalk (cycleGraph n) x p ∧ ∃ i : Fin (N + 1), p i = z1 ∨ p i = zB) →
          ∃! τ : Fin (N + 1), (p τ = z1 ∨ p τ = zB) ∧
            ∀ j : Fin τ.val, p ⟨j.val, by omega⟩ ≠ z1 ∧ p ⟨j.val, by omega⟩ ≠ zB := by
        intro p ⟨_, hex⟩
        have hex' : ∃ m : ℕ, ∃ hm : m ≤ N, p ⟨m, by omega⟩ = z1 ∨ p ⟨m, by omega⟩ = zB :=
          let ⟨i, hi⟩ := hex; ⟨i.val, Nat.le_of_lt_succ i.isLt, hi⟩
        let t0 := Nat.find hex'
        obtain ⟨ht0_le, ht0_eq⟩ := Nat.find_spec hex'
        refine ⟨⟨t0, by omega⟩, ⟨ht0_eq, fun j => ?_⟩, fun t' ⟨ht'_eq, ht'_min⟩ => ?_⟩
        · have hjlt : j.val < t0 := j.isLt
          by_contra hnot
          have hjle : j.val ≤ N := by omega
          have h1 : p ⟨j.val, by omega⟩ = z1 ∨ p ⟨j.val, by omega⟩ = zB := by
            by_cases hz1 : p ⟨j.val, by omega⟩ = z1
            · exact Or.inl hz1
            · right; by_contra hzB; exact hnot ⟨hz1, hzB⟩
          exact Nat.find_min hex' hjlt ⟨hjle, h1⟩
        · apply Fin.ext
          dsimp
          have hle1 : t0 ≤ t'.val := Nat.find_min' hex' ⟨Nat.le_of_lt_succ t'.isLt, ht'_eq⟩
          by_contra hne
          have hlt : t0 < t'.val := by omega
          have hmin := ht'_min ⟨t0, hlt⟩
          rcases ht0_eq with h1 | h2
          · exact hmin.1 h1
          · exact hmin.2 h2
      have hlhs : ∑ p : Fin (N + 1) → Fin n,
          (if isWalk (cycleGraph n) x p ∧ ∃ i : Fin (N + 1), p i = z1 ∨ p i = zB
            then walkWeight (cycleGraph n) p else 0) =
        ∑ τ : Fin (N + 1), ∑ p : Fin (N + 1) → Fin n,
          (if isWalk (cycleGraph n) x p ∧ (p τ = z1 ∨ p τ = zB) ∧
              ∀ j : Fin τ.val, p ⟨j.val, by omega⟩ ≠ z1 ∧ p ⟨j.val, by omega⟩ ≠ zB
            then walkWeight (cycleGraph n) p else 0) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro p _
        by_cases hp : isWalk (cycleGraph n) x p ∧ ∃ i : Fin (N + 1), p i = z1 ∨ p i = zB
        · rw [if_pos hp]
          obtain ⟨t0, ht0, huniq_t⟩ := huniq p hp
          rw [Finset.sum_eq_single t0]
          · rw [if_pos ⟨hp.1, ht0⟩]
          · intro t _ ht; rw [if_neg (fun h => ht (huniq_t t h.2))]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg hp]; symm
          apply Finset.sum_eq_zero; intro t _
          rw [if_neg (fun h => hp ⟨h.1, t, h.2.1⟩)]
      rw [hlhs]
      have hrange : (∑ τ : Fin (N + 1), ∑ p : Fin (N + 1) → Fin n,
          (if isWalk (cycleGraph n) x p ∧ (p τ = z1 ∨ p τ = zB) ∧
              ∀ j : Fin τ.val, p ⟨j.val, by omega⟩ ≠ z1 ∧ p ⟨j.val, by omega⟩ ≠ zB
            then walkWeight (cycleGraph n) p else 0)) =
        ∑ τ ∈ Finset.range (N + 1), if hτ : τ < N + 1 then
          ∑ p : Fin (N + 1) → Fin n,
            (if isWalk (cycleGraph n) x p ∧ (p ⟨τ, hτ⟩ = z1 ∨ p ⟨τ, hτ⟩ = zB) ∧
                ∀ j : Fin τ, p ⟨j.val, by omega⟩ ≠ z1 ∧ p ⟨j.val, by omega⟩ ≠ zB
              then walkWeight (cycleGraph n) p else 0) else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl; intro τ _; simp [τ.isLt]
      rw [hrange]
      apply Finset.sum_congr rfl
      intro τ hτ
      have hτ' : τ < N + 1 := Finset.mem_range.mp hτ
      simp only [hτ', dite_true]
      have hsplit : τ + (N - τ) = N := by omega
      let eN : (Fin (N + 1) → Fin n) ≃ (Fin (τ + (N - τ) + 1) → Fin n) :=
        Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl _)
      have hsum_τ : ∑ p : Fin (τ + (N - τ) + 1) → Fin n,
          (if isWalk (cycleGraph n) x p ∧ (p ⟨τ, by omega⟩ = z1 ∨ p ⟨τ, by omega⟩ = zB) ∧
              ∀ j : Fin τ, p ⟨j.val, by omega⟩ ≠ z1 ∧ p ⟨j.val, by omega⟩ ≠ zB
            then walkWeight (cycleGraph n) p else 0) =
          (∑ q : Fin (τ + 1) → Fin n, if firstHit1B hn x z1 q then walkWeight (cycleGraph n) q else 0) +
          (∑ q : Fin (τ + 1) → Fin n, if firstHit1B hn x zB q then walkWeight (cycleGraph n) q else 0) := by
        rw [← Finset.sum_add_distrib]
        let φ : (Fin (τ + (N - τ) + 1) → Fin n) ≃ ((Fin (τ + 1) → Fin n) × (Fin (N - τ) → Fin n)) :=
          { toFun := fun p => (fun i => p ⟨i.val, by omega⟩, fun j => p ⟨τ + 1 + j.val, by omega⟩)
            invFun := fun qr => fun i =>
              if h : i.val ≤ τ then qr.1 ⟨i.val, by omega⟩ else qr.2 ⟨i.val - (τ + 1), by omega⟩
            left_inv := fun p => by
              funext i; by_cases h : i.val ≤ τ
              · simp [h]
              · simp only [h, dite_false]; congr 1; apply Fin.ext; dsimp; omega
            right_inv := fun ⟨q, r⟩ => by
              ext i
              · simp [Nat.le_of_lt_succ i.isLt]
              · have h : ¬ (τ + 1 + i.val ≤ τ) := by omega
                simp [h] }
        rw [← Equiv.sum_comp φ.symm, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro q _
        by_cases hq : firstHit1B hn x z1 q ∨ firstHit1B hn x zB q
        · have hrhs : (if firstHit1B hn x z1 q then walkWeight (cycleGraph n) q else 0) +
              (if firstHit1B hn x zB q then walkWeight (cycleGraph n) q else 0) =
              walkWeight (cycleGraph n) q := by
            rcases hq with h1 | h2
            · have hn2' : ¬ firstHit1B hn x zB q := fun h => hz1B_ne (h1.2.1.symm.trans h.2.1)
              rw [if_pos h1, if_neg hn2', add_zero]
            · have hn1' : ¬ firstHit1B hn x z1 q := fun h => hz1B_ne (h.2.1.symm.trans h2.2.1)
              rw [if_neg hn1', if_pos h2, zero_add]
          rw [hrhs]
          have hqwalk : isWalk (cycleGraph n) x q := hq.elim (fun h => h.1) (fun h => h.1)
          have hqlast : q (Fin.last τ) = z1 ∨ q (Fin.last τ) = zB :=
            hq.elim (fun h => Or.inl h.2.1) (fun h => Or.inr h.2.1)
          have hqavoid : ∀ j : Fin τ, q j.castSucc ≠ z1 ∧ q j.castSucc ≠ zB :=
            hq.elim (fun h => h.2.2) (fun h => h.2.2)
          have hterm : ∀ r : Fin (N - τ) → Fin n,
              (if isWalk (cycleGraph n) x (φ.symm (q, r)) ∧
                  ((φ.symm (q, r)) ⟨τ, by omega⟩ = z1 ∨ (φ.symm (q, r)) ⟨τ, by omega⟩ = zB) ∧
                  ∀ j : Fin τ, (φ.symm (q, r)) ⟨j.val, by omega⟩ ≠ z1 ∧ (φ.symm (q, r)) ⟨j.val, by omega⟩ ≠ zB
                then walkWeight (cycleGraph n) (φ.symm (q, r)) else 0) =
              walkWeight (cycleGraph n) q *
                (if isWalk (cycleGraph n) (q (Fin.last τ)) (Fin.cons (q (Fin.last τ)) r)
                  then walkWeight (cycleGraph n) (Fin.cons (q (Fin.last τ)) r) else 0) := by
            intro r
            have hcat : φ.symm (q, r) = walkConcat q (Fin.cons (q (Fin.last τ)) r) := by
              funext i; unfold walkConcat; simp only [φ, Equiv.coe_fn_symm_mk]
              by_cases h : i.val ≤ τ
              · simp [h]
              · simp only [h, dite_false]
                have hsucc : (⟨i.val - τ, by omega⟩ : Fin (N - τ + 1)) =
                    (⟨i.val - (τ + 1), by omega⟩ : Fin (N - τ)).succ := by ext; simp [Fin.succ]; omega
                rw [hsucc, Fin.cons_succ]
            rw [hcat]
            have hpt : walkConcat q (Fin.cons (q (Fin.last τ)) r) ⟨τ, by omega⟩ = q (Fin.last τ) :=
              walkConcat_left q _ (Fin.last τ)
            have hpj : ∀ j : Fin τ, walkConcat q (Fin.cons (q (Fin.last τ)) r) ⟨j.val, by omega⟩ = q j.castSucc :=
              fun j => walkConcat_left q _ j.castSucc
            have hiff : isWalk (cycleGraph n) x (walkConcat q (Fin.cons (q (Fin.last τ)) r)) ↔
                isWalk (cycleGraph n) (q (Fin.last τ)) (Fin.cons (q (Fin.last τ)) r) := by
              constructor
              · intro hw
                refine ⟨by simp, fun j => ?_⟩
                have h1 := walkConcat_right q (Fin.cons (q (Fin.last τ)) r) (by simp) j.castSucc
                have h2 := walkConcat_right q (Fin.cons (q (Fin.last τ)) r) (by simp) j.succ
                have hadj := hw.2 ⟨τ + j.val, by omega⟩
                have heq1 : (⟨τ + j.val, by omega⟩ : Fin (τ + (N - τ))).castSucc = ⟨τ + j.castSucc.val, by omega⟩ := by ext; simp
                have heq2 : (⟨τ + j.val, by omega⟩ : Fin (τ + (N - τ))).succ = ⟨τ + j.succ.val, by omega⟩ := by ext; simp; omega
                rw [heq1, h1, heq2, h2] at hadj; exact hadj
              · intro hrw; exact walkConcat_isWalk hqwalk hrw
            rw [hpt]; simp_rw [hpj]
            by_cases hrw : isWalk (cycleGraph n) (q (Fin.last τ)) (Fin.cons (q (Fin.last τ)) r)
            · rw [if_pos ⟨hiff.mpr hrw, hqlast, hqavoid⟩, if_pos hrw]
              exact walkConcat_weight q (Fin.cons (q (Fin.last τ)) r) (by simp)
            · rw [if_neg (fun h => hrw (hiff.mp h.1)), if_neg hrw, mul_zero]
          simp_rw [hterm, ← Finset.mul_sum]
          have hsum_r : ∑ r : Fin (N - τ) → Fin n,
              (if isWalk (cycleGraph n) (q (Fin.last τ)) (Fin.cons (q (Fin.last τ)) r)
                then walkWeight (cycleGraph n) (Fin.cons (q (Fin.last τ)) r) else 0) = 1 := by
            have := sum_isWalk_weight hn2 (cycleGraph n) hG (N - τ) (q (Fin.last τ))
            rw [← this]
            let e0 : (Fin (N - τ + 1) → Fin n) ≃ (Fin n × (Fin (N - τ) → Fin n)) :=
              { toFun := fun p => (p 0, fun j => p j.succ)
                invFun := fun p => Fin.cons p.1 p.2
                left_inv := fun p => by funext i; refine Fin.cases ?_ ?_ i <;> simp
                right_inv := fun p => by ext <;> simp }
            rw [← Equiv.sum_comp e0.symm, Fintype.sum_prod_type]; symm
            rw [Finset.sum_eq_single (q (Fin.last τ))]
            · rfl
            · intro a _ ha; apply Finset.sum_eq_zero; intro r _
              have hnw : ¬ isWalk (cycleGraph n) (q (Fin.last τ)) (Fin.cons a r) := fun h => ha h.1
              simp [e0, hnw]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum_r, mul_one]
        · push Not at hq
          rw [if_neg hq.1, if_neg hq.2, add_zero]
          apply Finset.sum_eq_zero; intro r _
          rw [if_neg]
          rintro ⟨hw, hlast, hav⟩
          have hqwalk : isWalk (cycleGraph n) x q := by
            refine ⟨by simpa [φ] using hw.1, fun i => ?_⟩
            have hadj := hw.2 ⟨i.val, by omega⟩
            have h1 : (φ.symm (q, r)) (⟨i.val, by omega⟩ : Fin (τ + (N - τ))).castSucc = q i.castSucc := by
              have hle : i.val ≤ τ := Nat.le_of_lt i.isLt
              simp only [φ, Equiv.coe_fn_symm_mk, Fin.val_castSucc, hle, dite_true]; rfl
            have h2 : (φ.symm (q, r)) (⟨i.val, by omega⟩ : Fin (τ + (N - τ))).succ = q i.succ := by
              have hle : i.val + 1 ≤ τ := Nat.succ_le_of_lt i.isLt
              simp only [φ, Equiv.coe_fn_symm_mk, Fin.val_succ, hle, dite_true]; rfl
            rwa [h1, h2] at hadj
          have hql : q (Fin.last τ) = z1 ∨ q (Fin.last τ) = zB := by
            simpa [φ, Fin.last] using hlast
          have hqav : ∀ j : Fin τ, q j.castSucc ≠ z1 ∧ q j.castSucc ≠ zB := fun j => by
            have h := hav j
            have hle : j.val ≤ τ := Nat.le_of_lt j.isLt
            simp only [φ, Equiv.coe_fn_symm_mk, hle, dite_true] at h
            exact h
          rcases hql with h1 | h2
          · exact hq.1 ⟨hqwalk, h1, hqav⟩
          · exact hq.2 ⟨hqwalk, h2, hqav⟩
      rw [← hsum_τ, ← Equiv.sum_comp eN]
      apply Finset.sum_congr rfl; intro p _
      have hval : ∀ i : Fin (N + 1), eN p ⟨i.val, by omega⟩ = p i := fun i => by simp [eN, finCongr]
      have hwalk : isWalk (cycleGraph n) x (eN p) ↔ isWalk (cycleGraph n) x p := by
        constructor
        · intro ⟨h0, ha⟩; refine ⟨by simpa [eN, finCongr] using h0, fun i => ?_⟩
          have h1 := ha ⟨i.val, by omega⟩
          have hc1 : eN p (⟨i.val, by omega⟩ : Fin (τ + (N - τ))).castSucc = p i.castSucc := hval i.castSucc
          have hc2 : eN p (⟨i.val, by omega⟩ : Fin (τ + (N - τ))).succ = p i.succ := hval i.succ
          rwa [hc1, hc2] at h1
        · intro ⟨h0, ha⟩; refine ⟨by simpa [eN, finCongr] using h0, fun i => ?_⟩
          have h1 := ha ⟨i.val, by omega⟩
          have hc1 : eN p i.castSucc = p (⟨i.val, by omega⟩ : Fin N).castSucc := hval (⟨i.val, by omega⟩ : Fin N).castSucc
          have hc2 : eN p i.succ = p (⟨i.val, by omega⟩ : Fin N).succ := hval (⟨i.val, by omega⟩ : Fin N).succ
          rwa [hc1, hc2]
      have hpt : eN p ⟨τ, by omega⟩ = p ⟨τ, hτ'⟩ := hval ⟨τ, hτ'⟩
      have hpj : ∀ j : Fin τ, eN p ⟨j.val, by omega⟩ = p ⟨j.val, by omega⟩ := fun j => hval ⟨j.val, by omega⟩
      have hwt : walkWeight (cycleGraph n) (eN p) = walkWeight (cycleGraph n) p := by
        unfold walkWeight
        rw [← Equiv.prod_comp (finCongr hsplit).symm]
        apply Finset.prod_congr rfl; intro i _
        have h1 : eN p ((finCongr hsplit).symm i).castSucc = p i.castSucc := by simp [eN, finCongr]
        rw [h1]
      simp only [hwalk, hpt, hpj, hwt]
    rw [← ENNReal.tsum_add, ENNReal.tsum_eq_iSup_nat]
    apply le_antisymm
    · refine iSup_le fun M => ?_
      cases M with
      | zero => simp
      | succ N =>
        rw [Finset.sum_add_distrib, ← hcomb N, ← sum_isWalk_weight hn2 (cycleGraph n) hG N x]
        apply Finset.sum_le_sum; intro p _
        by_cases h : isWalk (cycleGraph n) x p ∧ ∃ i : Fin (N + 1), p i = z1 ∨ p i = zB
        · rw [if_pos h, if_pos h.1]
        · rw [if_neg h]; exact bot_le
    · have hbound : ∀ m : ℕ,
          1 ≤ (⨆ M : ℕ, ∑ τ ∈ Finset.range M,
            ((∑ p : Fin (τ + 1) → Fin n, if firstHit1B hn x z1 p then walkWeight (cycleGraph n) p else 0) +
             (∑ p : Fin (τ + 1) → Fin n, if firstHit1B hn x zB p then walkWeight (cycleGraph n) p else 0))) +
          (1 - ((n : ENNReal) ^ n)⁻¹) ^ m := by
        intro m
        let N := m * n
        calc (1 : ENNReal)
          = (∑ p : Fin (N + 1) → Fin n,
              if isWalk (cycleGraph n) x p ∧ ∃ i : Fin (N + 1), p i = z1 ∨ p i = zB
                then walkWeight (cycleGraph n) p else 0) +
            (∑ p : Fin (N + 1) → Fin n,
              if isWalk (cycleGraph n) x p ∧ ¬ ∃ i : Fin (N + 1), p i = z1 ∨ p i = zB
                then walkWeight (cycleGraph n) p else 0) := by
              rw [← Finset.sum_add_distrib, ← sum_isWalk_weight hn2 (cycleGraph n) hG N x]
              apply Finset.sum_congr rfl; intro p _
              by_cases hw : isWalk (cycleGraph n) x p
              · by_cases he : ∃ i : Fin (N + 1), p i = z1 ∨ p i = zB <;> simp [hw, he]
              · simp [hw]
          _ ≤ (⨆ M : ℕ, ∑ τ ∈ Finset.range M,
                ((∑ p : Fin (τ + 1) → Fin n, if firstHit1B hn x z1 p then walkWeight (cycleGraph n) p else 0) +
                 (∑ p : Fin (τ + 1) → Fin n, if firstHit1B hn x zB p then walkWeight (cycleGraph n) p else 0))) +
              (1 - ((n : ENNReal) ^ n)⁻¹) ^ m := by
              apply add_le_add
              · rw [hcomb N, ← Finset.sum_add_distrib]
                exact le_iSup (fun M => ∑ τ ∈ Finset.range M,
                  ((∑ p : Fin (τ + 1) → Fin n, if firstHit1B hn x z1 p then walkWeight (cycleGraph n) p else 0) +
                   (∑ p : Fin (τ + 1) → Fin n, if firstHit1B hn x zB p then walkWeight (cycleGraph n) p else 0))) (N + 1)
              · calc (∑ p : Fin (N + 1) → Fin n,
                      if isWalk (cycleGraph n) x p ∧ ¬ ∃ i : Fin (N + 1), p i = z1 ∨ p i = zB
                        then walkWeight (cycleGraph n) p else 0)
                  ≤ avoidWeight (cycleGraph n) x z1 N := by
                      unfold avoidWeight
                      apply Finset.sum_le_sum; intro p _
                      by_cases h : isWalk (cycleGraph n) x p ∧ ¬ ∃ i : Fin (N + 1), p i = z1 ∨ p i = zB
                      · have hav : ∀ i : Fin (N + 1), p i ≠ z1 := fun i hi => h.2 ⟨i, Or.inl hi⟩
                        rw [if_pos h, if_pos ⟨h.1, hav⟩]
                      · rw [if_neg h]; exact bot_le
                  _ ≤ (1 - ((n : ENNReal) ^ n)⁻¹) ^ m := avoidWeight_pow_bound hn2 (cycleGraph n) hG z1 m x
      have hlt1 : 1 - ((n : ENNReal) ^ n)⁻¹ < 1 := by
        have hpos : (0 : ENNReal) < ((n : ENNReal) ^ n)⁻¹ := by
          rw [pos_iff_ne_zero]
          exact ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (ENNReal.natCast_ne_top n))
        exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ne_of_gt hpos)
      have htend := Filter.Tendsto.const_add
        (⨆ M : ℕ, ∑ τ ∈ Finset.range M,
          ((∑ p : Fin (τ + 1) → Fin n, if firstHit1B hn x z1 p then walkWeight (cycleGraph n) p else 0) +
           (∑ p : Fin (τ + 1) → Fin n, if firstHit1B hn x zB p then walkWeight (cycleGraph n) p else 0)))
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt1)
      rw [add_zero] at htend
      exact ge_of_tendsto htend (Filter.Eventually.of_forall hbound)
  have hdecomp : weissLast (cycleGraph n) x z0 =
      (∑' τ : ℕ, ∑ p : Fin (τ + 1) → Fin n,
        if firstHit1B hn x z1 p then walkWeight (cycleGraph n) p else 0) * weissLast (cycleGraph n) z1 z0 +
      (∑' τ : ℕ, ∑ p : Fin (τ + 1) → Fin n,
        if firstHit1B hn x zB p then walkWeight (cycleGraph n) p else 0) * weissLast (cycleGraph n) zB z0 := by
    have hfin : ∀ (u : Fin n) (k : ℕ),
        (∑' p : {p : Fin (k + 1) → Fin n // weissTour (cycleGraph n) u z0 p},
          ∏ i : Fin k, (((cycleGraph n).neighborSet (p.val i.castSucc)).ncard : ENNReal)⁻¹) =
        ∑ p : Fin (k + 1) → Fin n, if weissTour (cycleGraph n) u z0 p then walkWeight (cycleGraph n) p else 0 := by
      intro u k
      rw [tsum_fintype]
      change (∑ p : {p : Fin (k + 1) → Fin n // weissTour (cycleGraph n) u z0 p}, walkWeight (cycleGraph n) p.val) = _
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype (Finset.univ.filter (weissTour (cycleGraph n) u z0)) (by simp)
        (fun p => walkWeight (cycleGraph n) p)).symm
    have hprod_eq : ∀ c : Fin n,
        (∑' τ : ℕ, ∑ p : Fin (τ + 1) → Fin n,
          if firstHit1B hn x c p then walkWeight (cycleGraph n) p else 0) * weissLast (cycleGraph n) c z0 =
        ∑' k : ℕ, ∑ τ ∈ Finset.range (k + 1),
          (∑ p₁ : Fin (τ + 1) → Fin n, if firstHit1B hn x c p₁ then walkWeight (cycleGraph n) p₁ else 0) *
          (∑ p₂ : Fin (k - τ + 1) → Fin n, if weissTour (cycleGraph n) c z0 p₂ then walkWeight (cycleGraph n) p₂ else 0) := by
      intro c
      unfold weissLast
      simp_rw [hfin c]
      rw [← ENNReal.tsum_mul_right]
      simp_rw [← ENNReal.tsum_mul_left]
      rw [← ENNReal.tsum_prod' (f := fun ab : ℕ × ℕ =>
        (∑ p : Fin (ab.1 + 1) → Fin n, if firstHit1B hn x c p then walkWeight (cycleGraph n) p else 0) *
        (∑ p : Fin (ab.2 + 1) → Fin n, if weissTour (cycleGraph n) c z0 p then walkWeight (cycleGraph n) p else 0))]
      let eProd : (ℕ × ℕ) ≃ (Σ k : ℕ, Fin (k + 1)) :=
        { toFun := fun ⟨a, b⟩ => ⟨a + b, ⟨a, by omega⟩⟩
          invFun := fun ⟨k, i⟩ => ⟨i.val, k - i.val⟩
          left_inv := fun ⟨a, b⟩ => by ext <;> dsimp <;> omega
          right_inv := fun ⟨k, i⟩ => by
            refine Sigma.ext (by dsimp; omega) ?_
            exact (Fin.heq_ext_iff (by dsimp; omega)).mpr rfl }
      rw [← Equiv.tsum_eq eProd.symm, ENNReal.tsum_sigma']
      congr 1; funext k
      rw [tsum_fintype]
      dsimp only [eProd, Equiv.coe_fn_symm_mk]
      rw [Fin.sum_univ_eq_sum_range (fun τ =>
        (∑ p₁ : Fin (τ + 1) → Fin n, if firstHit1B hn x c p₁ then walkWeight (cycleGraph n) p₁ else 0) *
        (∑ p₂ : Fin (k - τ + 1) → Fin n, if weissTour (cycleGraph n) c z0 p₂ then walkWeight (cycleGraph n) p₂ else 0))]
    rw [hprod_eq z1, hprod_eq zB, ← ENNReal.tsum_add]
    unfold weissLast; simp_rw [hfin x]
    congr 1; funext k
    rw [← Finset.sum_add_distrib]
    have htour_uniq : ∀ p : Fin (k + 1) → Fin n, weissTour (cycleGraph n) x z0 p →
        ∃! τ : Fin (k + 1), (p τ = z1 ∨ p τ = zB) ∧
          ∀ j : Fin τ.val, p ⟨j.val, by omega⟩ ≠ z1 ∧ p ⟨j.val, by omega⟩ ≠ zB := by
      intro p hp
      have hex : ∃ m : ℕ, ∃ hm : m ≤ k, p ⟨m, by omega⟩ = z1 ∨ p ⟨m, by omega⟩ = zB := by
        obtain ⟨i, hi⟩ := hp.2.2.2.2 z1 (fun h => by have := congrArg Fin.val h; dsimp [z1, z0] at this; omega)
        exact ⟨i.val, by omega, Or.inl hi⟩
      let t0 := Nat.find hex
      obtain ⟨ht0_le, ht0_eq⟩ := Nat.find_spec hex
      refine ⟨⟨t0, by omega⟩, ⟨ht0_eq, fun j => ?_⟩, fun t' ⟨ht'_eq, ht'_min⟩ => ?_⟩
      · have hjlt : j.val < t0 := j.isLt
        by_contra hnot
        have hjle : j.val ≤ k := by omega
        have h1 : p ⟨j.val, by omega⟩ = z1 ∨ p ⟨j.val, by omega⟩ = zB := by
            by_cases hz1 : p ⟨j.val, by omega⟩ = z1
            · exact Or.inl hz1
            · right; by_contra hzB; exact hnot ⟨hz1, hzB⟩
        exact Nat.find_min hex hjlt ⟨hjle, h1⟩
      · apply Fin.ext
        dsimp
        have hle1 : t0 ≤ t'.val := Nat.find_min' hex ⟨Nat.le_of_lt_succ t'.isLt, ht'_eq⟩
        by_contra hne
        have hlt : t0 < t'.val := by omega
        have hmin := ht'_min ⟨t0, hlt⟩
        rcases ht0_eq with h1 | h2
        · exact hmin.1 h1
        · exact hmin.2 h2
    have hsplit_k : (∑ p : Fin (k + 1) → Fin n,
        if weissTour (cycleGraph n) x z0 p then walkWeight (cycleGraph n) p else 0) =
      ∑ τ : Fin (k + 1), ∑ p : Fin (k + 1) → Fin n,
        if weissTour (cycleGraph n) x z0 p ∧ (p τ = z1 ∨ p τ = zB) ∧
            ∀ j : Fin τ.val, p ⟨j.val, by omega⟩ ≠ z1 ∧ p ⟨j.val, by omega⟩ ≠ zB
          then walkWeight (cycleGraph n) p else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro p _
      by_cases hp : weissTour (cycleGraph n) x z0 p
      · rw [if_pos hp]
        obtain ⟨t0, ht0, huniq⟩ := htour_uniq p hp
        rw [Finset.sum_eq_single t0]
        · rw [if_pos ⟨hp, ht0⟩]
        · intro t _ ht; rw [if_neg (fun h => ht (huniq t h.2))]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hp]; symm
        apply Finset.sum_eq_zero; intro t _
        rw [if_neg (fun h => hp h.1)]
    rw [hsplit_k]
    have hrange : (∑ τ : Fin (k + 1), ∑ p : Fin (k + 1) → Fin n,
        if weissTour (cycleGraph n) x z0 p ∧ (p τ = z1 ∨ p τ = zB) ∧
            ∀ j : Fin τ.val, p ⟨j.val, by omega⟩ ≠ z1 ∧ p ⟨j.val, by omega⟩ ≠ zB
          then walkWeight (cycleGraph n) p else 0) =
      ∑ τ ∈ Finset.range (k + 1), if hτ : τ < k + 1 then
        ∑ p : Fin (k + 1) → Fin n,
          if weissTour (cycleGraph n) x z0 p ∧ (p ⟨τ, hτ⟩ = z1 ∨ p ⟨τ, hτ⟩ = zB) ∧
              ∀ j : Fin τ, p ⟨j.val, by omega⟩ ≠ z1 ∧ p ⟨j.val, by omega⟩ ≠ zB
            then walkWeight (cycleGraph n) p else 0 else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl; intro τ _; simp [τ.isLt]
    rw [hrange]
    apply Finset.sum_congr rfl; intro τ hτ
    have hτ' : τ < k + 1 := Finset.mem_range.mp hτ
    simp only [hτ', dite_true]
    have hsplit : τ + (k - τ) = k := by omega
    let eK : (Fin (k + 1) → Fin n) ≃ (Fin (τ + (k - τ) + 1) → Fin n) :=
      Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl _)
    have hsum_τ : ∑ p : Fin (τ + (k - τ) + 1) → Fin n,
        (if weissTour (cycleGraph n) x z0 p ∧ (p ⟨τ, by omega⟩ = z1 ∨ p ⟨τ, by omega⟩ = zB) ∧
            ∀ j : Fin τ, p ⟨j.val, by omega⟩ ≠ z1 ∧ p ⟨j.val, by omega⟩ ≠ zB
          then walkWeight (cycleGraph n) p else 0) =
        (∑ p₁ : Fin (τ + 1) → Fin n, if firstHit1B hn x z1 p₁ then walkWeight (cycleGraph n) p₁ else 0) *
          (∑ p₂ : Fin (k - τ + 1) → Fin n, if weissTour (cycleGraph n) z1 z0 p₂ then walkWeight (cycleGraph n) p₂ else 0) +
        (∑ p₁ : Fin (τ + 1) → Fin n, if firstHit1B hn x zB p₁ then walkWeight (cycleGraph n) p₁ else 0) *
          (∑ p₂ : Fin (k - τ + 1) → Fin n, if weissTour (cycleGraph n) zB z0 p₂ then walkWeight (cycleGraph n) p₂ else 0) := by
      let φ : (Fin (τ + (k - τ) + 1) → Fin n) ≃ ((Fin (τ + 1) → Fin n) × (Fin (k - τ) → Fin n)) :=
        { toFun := fun p => (fun i => p ⟨i.val, by omega⟩, fun j => p ⟨τ + 1 + j.val, by omega⟩)
          invFun := fun qr => fun i =>
            if h : i.val ≤ τ then qr.1 ⟨i.val, by omega⟩ else qr.2 ⟨i.val - (τ + 1), by omega⟩
          left_inv := fun p => by
            funext i; by_cases h : i.val ≤ τ
            · simp [h]
            · simp only [h, dite_false]; congr 1; apply Fin.ext; dsimp; omega
          right_inv := fun ⟨q, r⟩ => by
            ext i
            · simp [Nat.le_of_lt_succ i.isLt]
            · have h : ¬ (τ + 1 + i.val ≤ τ) := by omega
              simp [h] }
      rw [← Equiv.sum_comp φ.symm, Fintype.sum_prod_type]
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro p₁ _
      by_cases hp1 : firstHit1B hn x z1 p₁ ∨ firstHit1B hn x zB p₁
      · let c := p₁ (Fin.last τ)
        have hc : c = z1 ∨ c = zB := hp1.elim (fun h => Or.inl h.2.1) (fun h => Or.inr h.2.1)
        have hrhs : (if firstHit1B hn x z1 p₁ then walkWeight (cycleGraph n) p₁ else 0) *
              (∑ p₂ : Fin (k - τ + 1) → Fin n, if weissTour (cycleGraph n) z1 z0 p₂ then walkWeight (cycleGraph n) p₂ else 0) +
            (if firstHit1B hn x zB p₁ then walkWeight (cycleGraph n) p₁ else 0) *
              (∑ p₂ : Fin (k - τ + 1) → Fin n, if weissTour (cycleGraph n) zB z0 p₂ then walkWeight (cycleGraph n) p₂ else 0) =
            walkWeight (cycleGraph n) p₁ *
              (∑ p₂ : Fin (k - τ + 1) → Fin n, if weissTour (cycleGraph n) c z0 p₂ then walkWeight (cycleGraph n) p₂ else 0) := by
          rcases hp1 with h1 | h2
          · have hn2' : ¬ firstHit1B hn x zB p₁ := fun h => hz1B_ne (h1.2.1.symm.trans h.2.1)
            rw [if_pos h1, if_neg hn2', zero_mul, add_zero]
            change _ = walkWeight (cycleGraph n) p₁ * _
            simp only [c, h1.2.1]
          · have hn1' : ¬ firstHit1B hn x z1 p₁ := fun h => hz1B_ne (h.2.1.symm.trans h2.2.1)
            rw [if_neg hn1', if_pos h2, zero_mul, zero_add]
            change _ = walkWeight (cycleGraph n) p₁ * _
            simp only [c, h2.2.1]
        rw [hrhs]
        have hp1_no0 : ∀ i : Fin (τ + 1), (p₁ i).val ≠ 0 :=
          hp1.elim (firstHit1B_no_zero hn (fun h => hx (Fin.ext h)))
            (firstHit1B_no_zero hn (fun h => hx (Fin.ext h)))
        have hp1_walk : isWalk (cycleGraph n) x p₁ := hp1.elim (fun h => h.1) (fun h => h.1)
        have hp1_av : ∀ j : Fin τ, p₁ j.castSucc ≠ z1 ∧ p₁ j.castSucc ≠ zB :=
          hp1.elim (fun h => h.2.2) (fun h => h.2.2)
        have hsum_r : (∑ p₂ : Fin (k - τ + 1) → Fin n,
              if weissTour (cycleGraph n) c z0 p₂ then walkWeight (cycleGraph n) p₂ else 0) =
            ∑ r : Fin (k - τ) → Fin n,
              if weissTour (cycleGraph n) c z0 (Fin.cons c r) then walkWeight (cycleGraph n) (Fin.cons c r) else 0 := by
          let e0 : (Fin (k - τ + 1) → Fin n) ≃ (Fin n × (Fin (k - τ) → Fin n)) :=
            { toFun := fun p => (p 0, fun j => p j.succ)
              invFun := fun p => Fin.cons p.1 p.2
              left_inv := fun p => by funext i; refine Fin.cases ?_ ?_ i <;> simp
              right_inv := fun p => by ext <;> simp }
          rw [← Equiv.sum_comp e0.symm, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single c]
          · rfl
          · intro a _ ha; apply Finset.sum_eq_zero; intro r _
            have hnw : ¬ weissTour (cycleGraph n) c z0 (Fin.cons a r) := fun h => ha h.1
            simp [e0, hnw]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum_r, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r _
        have hcat : φ.symm (p₁, r) = walkConcat p₁ (Fin.cons c r) := by
          funext i; unfold walkConcat; simp only [φ, Equiv.coe_fn_symm_mk]
          by_cases h : i.val ≤ τ
          · simp [h]
          · simp only [h, dite_false]
            have hsucc : (⟨i.val - τ, by omega⟩ : Fin (k - τ + 1)) =
                (⟨i.val - (τ + 1), by omega⟩ : Fin (k - τ)).succ := by ext; simp [Fin.succ]; omega
            rw [hsucc, Fin.cons_succ]
        rw [hcat]
        have hiff : (weissTour (cycleGraph n) x z0 (walkConcat p₁ (Fin.cons c r)) ∧
            (walkConcat p₁ (Fin.cons c r) ⟨τ, by omega⟩ = z1 ∨ walkConcat p₁ (Fin.cons c r) ⟨τ, by omega⟩ = zB) ∧
            ∀ j : Fin τ, walkConcat p₁ (Fin.cons c r) ⟨j.val, by omega⟩ ≠ z1 ∧
              walkConcat p₁ (Fin.cons c r) ⟨j.val, by omega⟩ ≠ zB) ↔
            weissTour (cycleGraph n) c z0 (Fin.cons c r) := by
          have hpt : walkConcat p₁ (Fin.cons c r) ⟨τ, by omega⟩ = c := walkConcat_left p₁ _ (Fin.last τ)
          have hpj : ∀ j : Fin τ, walkConcat p₁ (Fin.cons c r) ⟨j.val, by omega⟩ = p₁ j.castSucc :=
            fun j => walkConcat_left p₁ _ j.castSucc
          rw [hpt]; simp_rw [hpj]
          constructor
          · rintro ⟨htour, _, _⟩
            refine ⟨by simp, ?_, ?_, ?_, ?_⟩
            · have := walkConcat_right p₁ (Fin.cons c r) (by simp [c]) (Fin.last (k - τ))
              have hl : (⟨τ + (Fin.last (k - τ)).val, by omega⟩ : Fin (τ + (k - τ) + 1)) = Fin.last (τ + (k - τ)) := rfl
              rw [hl, htour.2.1] at this; exact this.symm
            · intro j
              have h1 := walkConcat_right p₁ (Fin.cons c r) (by simp [c]) j.castSucc
              have h2 := walkConcat_right p₁ (Fin.cons c r) (by simp [c]) j.succ
              have hadj := htour.2.2.1 ⟨τ + j.val, by omega⟩
              have heq1 : (⟨τ + j.val, by omega⟩ : Fin (τ + (k - τ))).castSucc = ⟨τ + j.castSucc.val, by omega⟩ := by ext; simp
              have heq2 : (⟨τ + j.val, by omega⟩ : Fin (τ + (k - τ))).succ = ⟨τ + j.succ.val, by omega⟩ := by ext; simp; omega
              rw [heq1, h1, heq2, h2] at hadj; exact hadj
            · intro j
              have h1 := walkConcat_right p₁ (Fin.cons c r) (by simp [c]) j.castSucc
              have hne := htour.2.2.2.1 ⟨τ + j.val, by omega⟩
              have heq1 : (⟨τ + j.val, by omega⟩ : Fin (τ + (k - τ))).castSucc = ⟨τ + j.castSucc.val, by omega⟩ := by ext; simp
              rw [heq1, h1] at hne; exact hne
            · intro z hz
              let c' := if c = z1 then zB else z1
              have hc'_ne0 : c' ≠ z0 := by
                rcases hc with h1 | h2
                · simp only [c', h1, ite_true]; intro h; have := congrArg Fin.val h; dsimp [zB, z0] at this; omega
                · simp only [c', h2, hz1B_ne.symm, ite_false]; intro h; have := congrArg Fin.val h; dsimp [z1, z0] at this; omega
              obtain ⟨i', hi'⟩ := htour.2.2.2.2 c' hc'_ne0
              have hi'_ge : τ ≤ i'.val := by
                by_contra hlt
                have hlt' : i'.val < τ := by omega
                have := walkConcat_left p₁ (Fin.cons c r) ⟨i'.val, by omega⟩
                have hi'_eq : p₁ (⟨i'.val, hlt'⟩ : Fin τ).castSucc = c' := by
                  have h1 : (⟨i'.val, by omega⟩ : Fin (τ + (k - τ) + 1)) = i'.castSucc := rfl
                  rw [h1, hi'] at this; exact this.symm
                have hav := hp1_av ⟨i'.val, hlt'⟩
                rcases hc with h1 | h2
                · simp only [c', h1, ite_true] at hi'_eq; exact hav.2 hi'_eq
                · simp only [c', h2, hz1B_ne.symm, ite_false] at hi'_eq; exact hav.1 hi'_eq
              have hi'_lt : i'.val < τ + (k - τ) := i'.isLt
              have hkt : 0 < k - τ := by omega
              let q_sub : Fin ((k - τ - 1) + 1) → Fin n := fun j => (Fin.cons c r : Fin (k - τ + 1) → Fin n) ⟨j.val, by have := j.isLt; omega⟩
              have hq_adj : ∀ j : Fin (k - τ - 1), (cycleGraph n).Adj (q_sub j.castSucc) (q_sub j.succ) := by
                intro j
                have h1 := walkConcat_right p₁ (Fin.cons c r) (by simp [c]) ⟨j.val, by omega⟩
                have h2 := walkConcat_right p₁ (Fin.cons c r) (by simp [c]) ⟨j.val + 1, by omega⟩
                have hadj := htour.2.2.1 ⟨τ + j.val, by omega⟩
                have heq1 : (⟨τ + j.val, by omega⟩ : Fin (τ + (k - τ))).castSucc = ⟨τ + j.val, by omega⟩ := by ext; simp
                have heq2 : (⟨τ + j.val, by omega⟩ : Fin (τ + (k - τ))).succ = ⟨τ + (j.val + 1), by omega⟩ := by ext; simp; omega
                rw [heq1, h1, heq2, h2] at hadj; exact hadj
              have hq_no0 : ∀ j : Fin ((k - τ - 1) + 1), (q_sub j).val ≠ 0 := by
                intro j h0
                have h1 := walkConcat_right p₁ (Fin.cons c r) (by simp [c]) ⟨j.val, by omega⟩
                have hne := htour.2.2.2.1 ⟨τ + j.val, by omega⟩
                have heq1 : (⟨τ + j.val, by omega⟩ : Fin (τ + (k - τ))).castSucc = ⟨τ + j.val, by omega⟩ := by ext; simp
                rw [heq1, h1] at hne
                exact hne (Fin.ext h0)
              have hi'_sub : i'.val - τ < k - τ := by omega
              have hq_i' : q_sub ⟨i'.val - τ, by omega⟩ = c' := by
                have h1 := walkConcat_right p₁ (Fin.cons c r) (by simp [c]) ⟨i'.val - τ, by omega⟩
                have heq : (⟨τ + (i'.val - τ), by omega⟩ : Fin (τ + (k - τ) + 1)) = i'.castSucc := by
                  ext; dsimp; omega
                rw [heq, hi'] at h1; exact h1.symm
              have hq_0 : q_sub 0 = c := by simp [q_sub]
              have hz_pos : 1 ≤ z.val := by
                by_contra h0; exact hz (Fin.ext (by dsimp [z0]; omega))
              have hz_le : z.val ≤ n - 1 := by omega
              have hmin : min (q_sub 0).val (q_sub ⟨i'.val - τ, by omega⟩).val ≤ z.val := by
                rw [hq_0, hq_i']
                rcases hc with h1 | h2
                · simp only [c', h1, ite_true, z1, zB]; omega
                · simp only [c', h2, hz1B_ne.symm, ite_false, z1, zB]; omega
              have hmax : z.val ≤ max (q_sub 0).val (q_sub ⟨i'.val - τ, by omega⟩).val := by
                rw [hq_0, hq_i']
                rcases hc with h1 | h2
                · simp only [c', h1, ite_true, z1, zB]; omega
                · simp only [c', h2, hz1B_ne.symm, ite_false, z1, zB]; omega
              obtain ⟨j, hj⟩ := cycleGraph_discrete_ivt hn q_sub hq_adj hq_no0 0 ⟨i'.val - τ, by omega⟩ z hmin hmax
              exact ⟨⟨j.val, by omega⟩, hj⟩
          · intro htour2
            refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hc, hp1_av⟩
            · have := walkConcat_left p₁ (Fin.cons c r) 0; simpa [hp1_walk.1] using this
            · have := walkConcat_right p₁ (Fin.cons c r) (by simp [c]) (Fin.last (k - τ))
              have hl : (⟨τ + (Fin.last (k - τ)).val, by omega⟩ : Fin (τ + (k - τ) + 1)) = Fin.last (τ + (k - τ)) := rfl
              rw [hl] at this; exact this.trans htour2.2.1
            · exact (walkConcat_isWalk hp1_walk ⟨htour2.1, htour2.2.2.1⟩).2
            · intro i
              by_cases hlt : i.val ≤ τ
              · have := walkConcat_left p₁ (Fin.cons c r) ⟨i.val, by omega⟩
                have heq : (⟨i.val, by omega⟩ : Fin (τ + (k - τ) + 1)) = i.castSucc := rfl
                rw [heq] at this; rw [this]
                exact fun h => hp1_no0 ⟨i.val, by omega⟩ (congrArg Fin.val h)
              · have := walkConcat_right p₁ (Fin.cons c r) (by simp [c]) ⟨i.val - τ, by omega⟩
                have heq : (⟨τ + (i.val - τ), by omega⟩ : Fin (τ + (k - τ) + 1)) = i.castSucc := by
                  ext; dsimp; omega
                rw [heq] at this; rw [this]
                exact htour2.2.2.2.1 ⟨i.val - τ, by omega⟩
            · intro z hz
              obtain ⟨j, hj⟩ := htour2.2.2.2.2 z hz
              refine ⟨⟨τ + j.val, by omega⟩, ?_⟩
              have := walkConcat_right p₁ (Fin.cons c r) (by simp [c]) j.castSucc
              have heq : (⟨τ + j.val, by omega⟩ : Fin (τ + (k - τ))).castSucc = ⟨τ + j.castSucc.val, by omega⟩ := by
                ext; simp
              rw [heq, this]; exact hj
        by_cases ht2 : weissTour (cycleGraph n) c z0 (Fin.cons c r)
        · rw [if_pos (hiff.mpr ht2), if_pos ht2]
          exact walkConcat_weight p₁ (Fin.cons c r) (by simp [c])
        · rw [if_neg (fun h => ht2 (hiff.mp h)), if_neg ht2, mul_zero]
      · push Not at hp1
        rw [if_neg hp1.1, if_neg hp1.2, zero_mul, zero_mul, add_zero]
        apply Finset.sum_eq_zero; intro r _
        rw [if_neg]
        rintro ⟨htour, hlast, hav⟩
        have hp1_walk : isWalk (cycleGraph n) x p₁ := by
          refine ⟨by simpa [φ] using htour.1, fun i => ?_⟩
          have hadj := htour.2.2.1 ⟨i.val, by omega⟩
          have h1 : (φ.symm (p₁, r)) (⟨i.val, by omega⟩ : Fin (τ + (k - τ))).castSucc = p₁ i.castSucc := by
            have hle : i.val ≤ τ := Nat.le_of_lt i.isLt
            simp only [φ, Equiv.coe_fn_symm_mk, Fin.val_castSucc, hle, dite_true]; rfl
          have h2 : (φ.symm (p₁, r)) (⟨i.val, by omega⟩ : Fin (τ + (k - τ))).succ = p₁ i.succ := by
            have hle : i.val + 1 ≤ τ := Nat.succ_le_of_lt i.isLt
            simp only [φ, Equiv.coe_fn_symm_mk, Fin.val_succ, hle, dite_true]; rfl
          rwa [h1, h2] at hadj
        have hp1_l : p₁ (Fin.last τ) = z1 ∨ p₁ (Fin.last τ) = zB := by simpa [φ, Fin.last] using hlast
        have hp1_av : ∀ j : Fin τ, p₁ j.castSucc ≠ z1 ∧ p₁ j.castSucc ≠ zB := fun j => by
          have h := hav j
          have hle : j.val ≤ τ := Nat.le_of_lt j.isLt
          simp only [φ, Equiv.coe_fn_symm_mk, hle, dite_true] at h
          exact h
        rcases hp1_l with h1 | h2
        · exact hp1.1 ⟨hp1_walk, h1, hp1_av⟩
        · exact hp1.2 ⟨hp1_walk, h2, hp1_av⟩
    rw [← hsum_τ, ← Equiv.sum_comp eK]
    apply Finset.sum_congr rfl; intro p _
    have hval : ∀ i : Fin (k + 1), eK p ⟨i.val, by omega⟩ = p i := fun i => by simp [eK, finCongr]
    have htour_iff : weissTour (cycleGraph n) x z0 (eK p) ↔ weissTour (cycleGraph n) x z0 p := by
      have hlast : eK p (Fin.last (τ + (k - τ))) = p (Fin.last k) := by
        have := hval (Fin.last k)
        convert this using 2; ext; simp [Fin.last]; omega
      constructor
      · intro ⟨h0, hl, ha, hny, hcov⟩
        refine ⟨by simpa [eK, finCongr] using h0, hlast.symm.trans hl,
          fun i => ?_, fun i => ?_, fun z hz => ?_⟩
        · have h1 := ha ⟨i.val, by omega⟩
          have hc1 : eK p (⟨i.val, by omega⟩ : Fin (τ + (k - τ))).castSucc = p i.castSucc := hval i.castSucc
          have hc2 : eK p (⟨i.val, by omega⟩ : Fin (τ + (k - τ))).succ = p i.succ := hval i.succ
          rwa [hc1, hc2] at h1
        · have h1 := hny ⟨i.val, by omega⟩
          have hc1 : eK p (⟨i.val, by omega⟩ : Fin (τ + (k - τ))).castSucc = p i.castSucc := hval i.castSucc
          rwa [hc1] at h1
        · obtain ⟨i, hi⟩ := hcov z hz
          refine ⟨⟨i.val, by omega⟩, ?_⟩
          have hc1 : eK p i.castSucc = p (⟨i.val, by omega⟩ : Fin k).castSucc := hval (⟨i.val, by omega⟩ : Fin k).castSucc
          rwa [hc1] at hi
      · intro ⟨h0, hl, ha, hny, hcov⟩
        refine ⟨by simpa [eK, finCongr] using h0, hlast.trans hl,
          fun i => ?_, fun i => ?_, fun z hz => ?_⟩
        · have h1 := ha ⟨i.val, by omega⟩
          have hc1 : eK p i.castSucc = p (⟨i.val, by omega⟩ : Fin k).castSucc := hval (⟨i.val, by omega⟩ : Fin k).castSucc
          have hc2 : eK p i.succ = p (⟨i.val, by omega⟩ : Fin k).succ := hval (⟨i.val, by omega⟩ : Fin k).succ
          rwa [hc1, hc2]
        · have h1 := hny ⟨i.val, by omega⟩
          have hc1 : eK p i.castSucc = p (⟨i.val, by omega⟩ : Fin k).castSucc := hval (⟨i.val, by omega⟩ : Fin k).castSucc
          rwa [hc1]
        · obtain ⟨i, hi⟩ := hcov z hz
          refine ⟨⟨i.val, by omega⟩, ?_⟩
          have hc1 : eK p (⟨i.val, by omega⟩ : Fin (τ + (k - τ))).castSucc = p i.castSucc := hval i.castSucc
          rwa [hc1]
    have hpt : eK p ⟨τ, by omega⟩ = p ⟨τ, hτ'⟩ := hval ⟨τ, hτ'⟩
    have hpj : ∀ j : Fin τ, eK p ⟨j.val, by omega⟩ = p ⟨j.val, by omega⟩ := fun j => hval ⟨j.val, by omega⟩
    have hwt : walkWeight (cycleGraph n) (eK p) = walkWeight (cycleGraph n) p := by
      unfold walkWeight
      rw [← Equiv.prod_comp (finCongr hsplit).symm]
      apply Finset.prod_congr rfl; intro i _
      have h1 : eK p ((finCongr hsplit).symm i).castSucc = p i.castSucc := by simp [eK, finCongr]
      rw [h1]
    simp only [htour_iff, hpt, hpj, hwt]
  rw [hdecomp, hrefl, ← add_mul, hhit_sum, one_mul]

private lemma weissCycle_uniform {n : ℕ} (G : SimpleGraph (Fin n)) (hcyc : weissCycle G) :
    ∀ x y : Fin n, weissLast G x y = if x = y then 0 else 1 / ((n - 1 : ℕ) : ENNReal) := by
  have hn : 3 ≤ n := hcyc.1
  have hn2 : 2 ≤ n := by omega
  obtain ⟨e⟩ := exists_iso_cycleGraph G hcyc
  have hcyc_unif : ∀ x y : Fin n,
      weissLast (cycleGraph n) x y = if x = y then 0 else 1 / ((n - 1 : ℕ) : ENNReal) := by
    have hconst : ∀ x y : Fin n, x ≠ y →
        weissLast (cycleGraph n) x y = weissLast (cycleGraph n) ⟨1, by omega⟩ ⟨0, by omega⟩ := by
      intro x y hxy
      let r := cycleGraph_rot hn (n - y.val)
      have hr := weissLast_congr_iso r x y
      have hry : r y = ⟨0, by omega⟩ := by
        ext; dsimp [r, cycleGraph_rot]
        rw [Nat.add_sub_of_le (le_of_lt y.isLt), Nat.mod_self]
      have hrx_ne : r x ≠ ⟨0, by omega⟩ := fun h => hxy (r.injective (h.trans hry.symm))
      rw [hry] at hr
      rw [hr, cycleGraph_weissLast_const hn (r x) hrx_ne]
    intro x y
    by_cases hxy : x = y
    · subst hxy; simp [weissLast_self hn2 (cycleGraph n) x]
    · simp only [hxy, ite_false]
      have hsum := weissLast_sum_eq_one hn2 (cycleGraph n) (cycleGraph_connected hn) x
      have hsum2 : ∑ z : Fin n, weissLast (cycleGraph n) x z =
          ((n - 1 : ℕ) : ENNReal) * weissLast (cycleGraph n) ⟨1, by omega⟩ ⟨0, by omega⟩ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), weissLast_self hn2 (cycleGraph n) x, zero_add]
        have hcongr : ∑ z ∈ Finset.univ.erase x, weissLast (cycleGraph n) x z =
            ∑ _z ∈ Finset.univ.erase x, weissLast (cycleGraph n) ⟨1, by omega⟩ ⟨0, by omega⟩ := by
          apply Finset.sum_congr rfl; intro z hz
          exact hconst x z (Finset.ne_of_mem_erase hz).symm
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsum2] at hsum
      have hne0 : ((n - 1 : ℕ) : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hneTop : ((n - 1 : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
      rw [hconst x y hxy]
      calc weissLast (cycleGraph n) ⟨1, by omega⟩ ⟨0, by omega⟩
        = ((n - 1 : ℕ) : ENNReal)⁻¹ * (((n - 1 : ℕ) : ENNReal) *
            weissLast (cycleGraph n) ⟨1, by omega⟩ ⟨0, by omega⟩) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hneTop, one_mul]
        _ = ((n - 1 : ℕ) : ENNReal)⁻¹ * 1 := by rw [hsum]
        _ = 1 / ((n - 1 : ℕ) : ENNReal) := by rw [mul_one, one_div]
  intro x y
  have h := weissLast_congr_iso e.symm x y
  rw [h, hcyc_unif (e.symm x) (e.symm y)]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hne : e.symm x ≠ e.symm y := fun h => hxy (e.symm.injective h)
    simp [hxy, hne]

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn G hG
  constructor
  · intro hunif
    by_cases hcomp : weissComplete G
    · exact Or.inr hcomp
    · left
      have hn3 : 3 ≤ n := by
        by_contra hlt
        have hn2 : n = 2 := by omega
        subst hn2
        apply hcomp
        intro u v huv
        obtain ⟨p⟩ := hG u v
        cases p with
        | nil => exact absurd rfl huv
        | @cons _ w _ hadj _ =>
          have hwu : w ≠ u := (G.ne_of_adj hadj).symm
          have hwv : w = v := by
            apply Fin.ext; omega
          exact hwv ▸ hadj
      exact nonadj_pair_disconnects_imp_cycle hn3 G hG hcomp
        (nonadj_pair_disconnects hn3 G hG hunif)
  · rintro (hcyc | hcomp)
    · exact weissCycle_uniform G hcyc
    · exact weissComplete_uniform hn G hG hcomp
