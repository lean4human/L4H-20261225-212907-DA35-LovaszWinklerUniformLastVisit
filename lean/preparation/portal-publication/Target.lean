import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Data.Set.Card

def weissTour {n k : ℕ} (G : SimpleGraph (Fin n)) (x y : Fin n)
    (p : Fin (k+1) → Fin n) : Prop :=
  p 0 = x ∧ p (Fin.last k) = y ∧
  (∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ)) ∧
  (∀ i : Fin k, p i.castSucc ≠ y) ∧
  (∀ z : Fin n, z ≠ y → ∃ i : Fin k, p i.castSucc = z)

noncomputable def weissLast {n : ℕ} (G : SimpleGraph (Fin n)) (x y : Fin n) : ENNReal :=
  ∑' k : ℕ, ∑' p : {p : Fin (k+1) → Fin n // weissTour G x y p},
    ∏ i : Fin k, ((G.neighborSet (p.val i.castSucc)).ncard : ENNReal)⁻¹

def weissComplete {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ u v : Fin n, u ≠ v → G.Adj u v

def weissCycle {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  3 ≤ n ∧ G.Connected ∧ ∀ v : Fin n, (G.neighborSet v).ncard = 2

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ G : SimpleGraph (Fin n), G.Connected →
    ((∀ x y : Fin n, weissLast G x y = if x = y then 0 else 1 / ((n - 1 : ℕ) : ENNReal)) ↔
      (weissCycle G ∨ weissComplete G))
