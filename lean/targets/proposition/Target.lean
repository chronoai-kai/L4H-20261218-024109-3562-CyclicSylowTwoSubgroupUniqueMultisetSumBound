import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (G : Type) [AddCommGroup G] [Fintype G]
      (P : Sylow 2 (Multiplicative G)),
      IsCyclic ↥(P.toSubgroup) →
      ∀ (g : Fin n → G),
        (∀ k : Fin n → ℕ,
          Finset.univ.sum k = n →
          Finset.univ.sum (fun i : Fin n => k i • g i) =
            Finset.univ.sum g →
          ∀ i, k i = 1) →
        2 ^ n - 2 ^ (Nat.log2 n) ≤ Fintype.card G
