import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (G : Type) [Group G] [Fintype G],
    (∃ (n : ℕ) (H : ℕ → Subgroup G),
      H 0 = ⊥ ∧ H n = ⊤ ∧
      (∀ i : ℕ, i ≤ n → (H i).Normal) ∧
      (∀ i : ℕ, i < n →
        H i ≤ H (i + 1) ∧
          ∃ p : ℕ, Nat.Prime p ∧
            Nat.card (H (i + 1)) = p * Nat.card (H i))) →
    Subgroup.center G = ⊥ →
    (Finset.univ.lcm fun x : G => (conjugatesOf x).ncard) = Nat.card G
