import Target
import Mathlib.Tactic

/-!
A search over all colorings of the 33 positions, run by the kernel. For each color one number
records what the positions colored so far imply for the later ones: if bit `64 * t + q` is set, then
the position `q` steps ahead, when it gets this color, is the last of `t + 2` terms of one color with
prime gaps. The lemmas below show that the search is sound.
-/

/-- Bit `p` is set for the primes `p` at most 31. -/
def primeMask : ℕ := 2693408940

/-- The bits at the multiples of 64 below 320. -/
def lowMask : ℕ := 115792089237316195429848086744074588617446056455769168919041760803882641915905

/-- The bit 320. -/
def doneBit : ℕ := 2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936576

/-- Record that the current position has the color of `a`, and move one step ahead. -/
def advance (a : ℕ) : ℕ :=
  Nat.shiftRight (Nat.lor (Nat.lor a 2693408940) (Nat.mul (Nat.land a 115792089237316195429848086744074588617446056455769168919041760803882641915905) 49684625402021325285925847040)) 1

/-- The search succeeds if every coloring of `n` further positions reaches seven terms. -/
def packSearch (n : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => false) (fun _ ih a b =>
    Bool.rec false
      (Bool.rec true (ih (Nat.shiftRight a 1) (advance b)) (Nat.beq (Nat.land b 2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936576) 0))
      (Bool.rec true (ih (advance a) (Nat.shiftRight b 1)) (Nat.beq (Nat.land a 2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936576) 0))) n

theorem packSearch_ok : packSearch 32 (advance 0) 0 = true := by decide +kernel

/-- Some sequence of `h + 1` terms of one color with prime gaps stops at `p`. -/
def Reach (c : ℕ → ℕ) : ℕ → ℕ → Prop
  | 0, _ => True
  | h + 1, p => ∃ q, q < p ∧ Nat.Prime (p - q) ∧ c q = c p ∧ Reach c h q

/-- What the bits of `a` say about the positions from `n` on. -/
def Sound (c : ℕ → ℕ) (n u a : ℕ) : Prop :=
  ∀ i, a.testBit i = true → n + i % 64 < 33 → c (n + i % 64) = u →
    Reach c (i / 64 + 1) (n + i % 64)

theorem Sound.zero (c : ℕ → ℕ) (n u : ℕ) : Sound c n u 0 := by
  intro i hi
  simp at hi

theorem Sound.shift {c : ℕ → ℕ} {n u a : ℕ} (h : Sound c n u a) :
    Sound c (n + 1) u (Nat.shiftRight a 1) := by
  intro i hi h1 h2
  have e1 : (i + 1) % 64 = i % 64 + 1 := by omega
  have e2 : (i + 1) / 64 = i / 64 := by omega
  have e3 : n + 1 + i % 64 = n + (i + 1) % 64 := by omega
  have hi' : a.testBit (i + 1) = true := by
    have : (a >>> 1).testBit i = true := hi
    rwa [Nat.testBit_shiftRight, Nat.add_comm] at this
  rw [e3] at h1 h2 ⊢
  have := h (i + 1) hi' h1 h2
  rwa [e2] at this

theorem primeMask_prime : ∀ q, primeMask.testBit q = true → Nat.Prime q := by
  intro q hq
  have hlt : q < 32 := by
    by_contra hcon
    have h1 : primeMask < 2 ^ q :=
      lt_of_lt_of_le (by decide : primeMask < 2 ^ 32) (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow h1] at hq
    exact Bool.false_ne_true hq
  have key : ∀ q < 32, primeMask.testBit q = true →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 ∨ q = 29 ∨
        q = 31 := by
    decide +kernel
  rcases key q hlt hq with h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num

theorem primeMask_lt : primeMask < 2 ^ 64 := by decide

/-- A product with a number whose bits sit at multiples of 64 puts copies of the mask there. -/
theorem testBit_mul_mask : ∀ l : ℕ, (∀ j, l.testBit j = true → j % 64 = 0) →
    ∀ i, (l * primeMask).testBit i = true →
      primeMask.testBit (i % 64) = true ∧ l.testBit (64 * (i / 64)) = true := by
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro hl i hi
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · rw [h0] at hi
      simp at hi
    have hmod : l % 2 ^ 64 = (l.testBit 0).toNat := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_mod_two_pow]
      rcases Nat.eq_zero_or_pos j with hj | hj
      · subst hj
        cases l.testBit 0 <;> simp
      · have h2 : ((l.testBit 0).toNat).testBit j = false := by
          apply Nat.testBit_lt_two_pow
          have : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
          cases l.testBit 0 <;> simp
          omega
        rw [h2]
        by_cases h3 : j < 64
        · have : l.testBit j = false := by
            by_contra h4
            have := hl j (by simpa using h4)
            omega
          simp [this]
        · simp [h3]
    have hdiv : l / 2 ^ 64 < l := Nat.div_lt_self hpos (by norm_num)
    have hbit : ∀ j, (l / 2 ^ 64).testBit j = l.testBit (64 + j) := fun j => by
      rw [Nat.testBit_div_two_pow, Nat.add_comm]
    have hl' : ∀ j, (l / 2 ^ 64).testBit j = true → j % 64 = 0 := by
      intro j hj
      rw [hbit] at hj
      have := hl _ hj
      omega
    have hsplit : l * primeMask =
        2 ^ 64 * (l / 2 ^ 64 * primeMask) + (l.testBit 0).toNat * primeMask := by
      conv_lhs => rw [← Nat.div_add_mod l (2 ^ 64), hmod]
      ring
    have hsmall : (l.testBit 0).toNat * primeMask < 2 ^ 64 := by
      have := primeMask_lt
      cases l.testBit 0 <;> simp
      omega
    rw [hsplit, Nat.testBit_two_pow_mul_add _ hsmall] at hi
    by_cases h3 : i < 64
    · rw [ite_eq_left h3] at hi
      have e1 : i % 64 = i := Nat.mod_eq_of_lt h3
      have e2 : 64 * (i / 64) = 0 := by omega
      rw [e1, e2]
      cases hb : l.testBit 0 with
      | false => rw [hb] at hi; simp at hi
      | true => rw [hb] at hi; exact ⟨by simpa using hi, rfl⟩
    · rw [ite_eq_right h3] at hi
      obtain ⟨h4, h5⟩ := ih _ hdiv hl' _ hi
      rw [hbit] at h5
      have e1 : (i - 64) % 64 = i % 64 := by omega
      have e2 : 64 + 64 * ((i - 64) / 64) = 64 * (i / 64) := by omega
      rw [e1] at h4
      rw [e2] at h5
      exact ⟨h4, h5⟩

theorem lowMask_bits : ∀ j, lowMask.testBit j = true → j % 64 = 0 := by
  intro j hj
  have hlt : j < 257 := by
    by_contra hcon
    have h1 : lowMask < 2 ^ j :=
      lt_of_lt_of_le (by decide +kernel : lowMask < 2 ^ 257)
        (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow h1] at hj
    exact Bool.false_ne_true hj
  have key : ∀ j < 257, lowMask.testBit j = true → j % 64 = 0 := by decide +kernel
  exact key j hlt hj

theorem advance_eq (a : ℕ) :
    advance a = Nat.shiftRight (a ||| primeMask ||| 2 ^ 64 * ((a &&& lowMask) * primeMask)) 1 := by
  have : (a &&& lowMask) * (2 ^ 64 * primeMask) = 2 ^ 64 * ((a &&& lowMask) * primeMask) := by ring
  rw [← this]
  rfl

theorem Sound.advance {c : ℕ → ℕ} {n u a : ℕ} (h : Sound c n u a) (hn : n < 33) (hu : c n = u) :
    Sound c (n + 1) u (advance a) := by
  rw [advance_eq]
  apply Sound.shift
  intro i hi h1 h2
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true] at hi
  have hstep : ∀ k, primeMask.testBit (i % 64) = true → Reach c k n →
      Reach c (k + 1) (n + i % 64) := by
    intro k hk hr
    have hp := primeMask_prime _ hk
    have := hp.pos
    exact ⟨n, by omega, by rwa [Nat.add_sub_cancel_left], hu.trans h2.symm, hr⟩
  rcases hi with (hi | hi) | hi
  · exact h i hi h1 h2
  · have hlt : i < 64 := by
      by_contra hcon
      have h3 : primeMask < 2 ^ i :=
        lt_of_lt_of_le primeMask_lt (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [Nat.testBit_lt_two_pow h3] at hi
      exact Bool.false_ne_true hi
    have e1 : i % 64 = i := Nat.mod_eq_of_lt hlt
    have e2 : i / 64 = 0 := by omega
    rw [e2]
    exact hstep 0 (by rwa [e1]) trivial
  · rw [Nat.testBit_two_pow_mul, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨h3, h4⟩ := hi
    obtain ⟨h5, h6⟩ := testBit_mul_mask (a &&& lowMask) (by
      intro j hj
      rw [Nat.testBit_and, Bool.and_eq_true] at hj
      exact lowMask_bits j hj.2) _ h4
    rw [Nat.testBit_and, Bool.and_eq_true] at h6
    have e1 : (i - 64) % 64 = i % 64 := by omega
    have e2 : 64 * ((i - 64) / 64) % 64 = 0 := by omega
    have e3 : 64 * ((i - 64) / 64) / 64 + 1 = i / 64 := by omega
    have := h _ h6.1 (by rw [e2]; omega) (by rw [e2]; exact hu)
    rw [e2, e3, Nat.add_zero] at this
    exact hstep _ (by rwa [e1] at h5) this

theorem doneBit_eq : doneBit = 2 ^ 320 := by decide +kernel

/-- If the bit at height six is set at the current position, seven terms stop there. -/
theorem Sound.done {c : ℕ → ℕ} {n u a : ℕ} (h : Sound c n u a) (hn : n < 33) (hu : c n = u)
    (hd : Nat.beq (Nat.land a (doneBit)) 0 = false) : Reach c 6 n := by
  have hb : a.testBit 320 = true := by
    by_contra hcon
    have h0 : a &&& doneBit = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and, doneBit_eq, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hj : 320 = j
      · subst hj
        simpa using hcon
      · simp [hj]
    have : Nat.beq (Nat.land a (doneBit)) 0 = true := by
      change Nat.beq (a &&& doneBit) 0 = true
      rw [h0]
      rfl
    rw [this] at hd
    exact Bool.false_ne_true hd.symm
  exact h 320 hb (by omega) hu

theorem packSearch_succ (m a b : ℕ) : packSearch (m + 1) a b =
    Bool.rec false
      (Bool.rec true (packSearch m (Nat.shiftRight a 1) (advance b))
        (Nat.beq (Nat.land b (doneBit)) 0))
      (Bool.rec true (packSearch m (advance a) (Nat.shiftRight b 1))
        (Nat.beq (Nat.land a (doneBit)) 0)) := rfl

theorem packSearch_spec {c : ℕ → ℕ} (hc : ∀ p, c p = 0 ∨ c p = 1) :
    ∀ m n a b, n + m = 33 → packSearch m a b = true → Sound c n 0 a → Sound c n 1 b →
      ∃ p < 33, Reach c 6 p := by
  intro m
  induction m with
  | zero => intro n a b _ hs; exact absurd hs Bool.false_ne_true
  | succ m ih =>
    intro n a b hnm hs ha hb
    rw [packSearch_succ] at hs
    have hn : n < 33 := by omega
    cases e1 : (Bool.rec true (packSearch m (advance a) (Nat.shiftRight b 1))
        (Nat.beq (Nat.land a (doneBit)) 0) : Bool) with
    | false => rw [e1] at hs; exact absurd hs Bool.false_ne_true
    | true =>
      rw [e1] at hs
      rcases hc n with h0 | h0
      · cases e2 : Nat.beq (Nat.land a (doneBit)) 0 with
        | false => exact ⟨n, hn, ha.done hn h0 e2⟩
        | true =>
          rw [e2] at e1
          exact ih (n + 1) _ _ (by omega) e1 (ha.advance hn h0) hb.shift
      · cases e2 : Nat.beq (Nat.land b (doneBit)) 0 with
        | false => exact ⟨n, hn, hb.done hn h0 e2⟩
        | true =>
          rw [e2] at hs
          exact ih (n + 1) _ _ (by omega) hs ha.shift (hb.advance hn h0)

/-- List the terms of a chain. -/
theorem Reach.terms {c : ℕ → ℕ} : ∀ h p, Reach c h p → ∃ x : ℕ → ℕ, x h = p ∧
    (∀ i ≤ h, x i ≤ p ∧ c (x i) = c p) ∧
    ∀ i < h, x i < x (i + 1) ∧ Nat.Prime (x (i + 1) - x i) := by
  intro h
  induction h with
  | zero =>
    intro p _
    exact ⟨fun _ => p, rfl, fun _ _ => ⟨le_refl _, rfl⟩, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ h ih =>
    rintro p ⟨q, h1, h2, h3, h4⟩
    obtain ⟨x, k1, k2, k3⟩ := ih q h4
    refine ⟨fun i => if i ≤ h then x i else p, by simp, ?_, ?_⟩
    · intro i hi
      by_cases hih : i ≤ h
      · have := k2 i hih
        simp only [hih, ite_true]
        exact ⟨by omega, this.2.trans h3⟩
      · simp [hih]
    · intro i hi
      by_cases hih : i < h
      · have e1 : i ≤ h := by omega
        have e2 : i + 1 ≤ h := by omega
        simp only [e1, e2, ite_true]
        exact k3 i hih
      · have e1 : i = h := by omega
        subst e1
        simp only [le_refl, ite_true, Nat.not_succ_le_self, ite_false, k1]
        exact ⟨h1, h2⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro c
  let d : ℕ → Fin 2 := fun p => if h : p < 33 then c ⟨p, h⟩ else 0
  have hd : ∀ p (h : p < 33), d p = c ⟨p, h⟩ := fun p h => dite_eq_left h
  let e : ℕ → ℕ := fun p => if d p = d 0 then 0 else 1
  have he : ∀ p, e p = 0 ∨ e p = 1 := by
    intro p
    by_cases h : d p = d 0
    · exact Or.inl (ite_eq_left h)
    · exact Or.inr (ite_eq_right h)
  have hed : ∀ p q, e p = e q → d p = d q := by
    intro p q h
    have h1 := (d p).isLt
    have h2 := (d q).isLt
    have h3 := (d 0).isLt
    by_cases hp : d p = d 0 <;> by_cases hq : d q = d 0
    · rw [hp, hq]
    · simp [e, hp, hq] at h
    · simp [e, hp, hq] at h
    · apply Fin.ext
      have hp' : (d p).val ≠ (d 0).val := fun h => hp (Fin.ext h)
      have hq' : (d q).val ≠ (d 0).val := fun h => hq (Fin.ext h)
      omega
  have h0 : e 0 = 0 := ite_eq_left rfl
  obtain ⟨p, hp, hr⟩ := packSearch_spec he 32 1 _ _ (by norm_num) packSearch_ok
    ((Sound.zero e 0 0).advance (by norm_num) h0) (Sound.zero e 1 1)
  obtain ⟨x, -, k2, k3⟩ := hr.terms
  have hx : ∀ i < 7, x i < 33 := fun i hi => lt_of_le_of_lt (k2 i (by omega)).1 hp
  let y : ℕ → Fin 33 := fun i => if h : x i < 33 then ⟨x i, h⟩ else 0
  have hy : ∀ i (h : i < 7), y i = ⟨x i, hx i h⟩ := fun i h => dite_eq_left (hx i h)
  refine ⟨y, d p, ?_, ?_⟩
  · intro i hi
    rw [hy i hi, ← hd (x i) (hx i hi)]
    exact hed _ _ (k2 i (by omega)).2
  · intro i hi
    rw [hy i (by omega), hy (i + 1) hi]
    exact k3 i (by omega)
