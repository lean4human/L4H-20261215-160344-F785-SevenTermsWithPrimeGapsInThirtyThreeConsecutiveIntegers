import Mathlib.Data.Nat.Prime.Basic

def wishpool_target_prop : Prop :=
  ∀ c : Fin 33 → Fin 2,
    ∃ (x : ℕ → Fin 33) (a : Fin 2),
      (∀ i < 7, c (x i) = a) ∧
      ∀ i : ℕ, i + 1 < 7 →
        x i < x (i + 1) ∧ Nat.Prime ((x (i + 1)).val - (x i).val)
