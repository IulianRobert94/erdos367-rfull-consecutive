import Mathlib

/-!
# The r-full part of two consecutive integers: an even-r ladder

`B r n` is the r-full part of `n` (the same definition as `Erdos367.B` in formal-conjectures).
For even `r`, the ladder `a 0 = 2`, `a (j+1) = (2 a j - 1)^r` satisfies
`(a j)^r ≤ 3^r * 2^(r*(j-1)) * (B r (a j) * B r (a j - 1))^(r-1)` for all `j ≥ 1`,
i.e. `B r (a_j) B r (a_j - 1) ≥ a_j^{r/(r-1)} / (3 * 2^(j-1))^{r/(r-1)}`.
-/

namespace RFullLadder

/-- The r-full part of `n`. -/
def B (r n : ℕ) : ℕ :=
  ∏ i ∈ n.factorization.support with r ≤ n.factorization i, i ^ n.factorization i

lemma B_pos (r n : ℕ) : 0 < B r n := by
  unfold B
  apply Finset.prod_pos
  intro p hp
  have hp' : p.Prime := by
    have := (Finset.mem_filter.mp hp).1
    exact Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using this)
  exact pow_pos hp'.pos _

lemma B_dvd_self (r n : ℕ) : B r n ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact dvd_zero _
  · conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    unfold B Finsupp.prod
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

lemma B_dvd_B {r x y : ℕ} (hxy : x ∣ y) (hy : y ≠ 0) : B r x ∣ B r y := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact hy (Nat.eq_zero_of_zero_dvd hxy)
  have hle : x.factorization ≤ y.factorization := (Nat.factorization_le_iff_dvd hx hy).mpr hxy
  unfold B
  refine dvd_trans (Finset.prod_dvd_prod_of_dvd _ (fun p => p ^ y.factorization p) ?_) ?_
  · intro p _
    exact pow_dvd_pow p (hle p)
  · apply Finset.prod_dvd_prod_of_subset
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    obtain ⟨h1, h2⟩ := hp
    have h3 : x.factorization p ≤ y.factorization p := hle p
    refine ⟨?_, le_trans h2 h3⟩
    rw [Finsupp.mem_support_iff] at h1 ⊢
    omega

lemma B_pow {r m : ℕ} (hm : m ≠ 0) (_hr : 0 < r) : B r (m ^ r) = m ^ r := by
  have hmr : m ^ r ≠ 0 := pow_ne_zero _ hm
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hmr]
  unfold B Finsupp.prod
  congr 1
  apply Finset.filter_true_of_mem
  intro p hp
  rw [Finsupp.mem_support_iff] at hp
  rw [Nat.factorization_pow] at hp ⊢
  simp only [Finsupp.smul_apply, smul_eq_mul] at hp ⊢
  have : 1 ≤ m.factorization p := by
    rcases Nat.eq_zero_or_pos (m.factorization p) with h | h
    · simp [h] at hp
    · exact h
  nlinarith

/-- For even `r` and `a ≥ 1`, `a (a - 1)` divides `(2a - 1)^r - 1`. -/
lemma key_dvd {r a : ℕ} (hr : Even r) (ha : 1 ≤ a) : a * (a - 1) ∣ (2 * a - 1) ^ r - 1 := by
  obtain ⟨k, hk⟩ := hr
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  have h2 : 2 * (b + 1) - 1 = 2 * b + 1 := by omega
  rw [h2, show b + 1 - 1 = b by omega]
  have hsq : (2 * b + 1) ^ 2 - 1 = 4 * ((b + 1) * b) := by
    have : (2 * b + 1) ^ 2 = 4 * ((b + 1) * b) + 1 := by ring
    omega
  have hpow : (2 * b + 1) ^ r = ((2 * b + 1) ^ 2) ^ k := by
    rw [← pow_mul]; congr 1; omega
  have h1 : (2 * b + 1) ^ 2 - 1 ∣ ((2 * b + 1) ^ 2) ^ k - 1 ^ k := Nat.sub_dvd_pow_sub_pow _ _ _
  rw [one_pow] at h1
  rw [hpow]
  exact dvd_trans (Dvd.intro_left 4 hsq.symm) h1

lemma coprime_pred {a : ℕ} (ha : 1 ≤ a) : Nat.Coprime a (a - 1) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  rw [show b + 1 - 1 = b by omega, add_comm]
  exact Nat.coprime_add_self_left.mpr (Nat.coprime_one_left b)

/-- The step: `N = (2a-1)^r` with `r` even gives `B(N) B(N-1) ≥ N B(a) B(a-1)`. -/
theorem step {r a : ℕ} (hr : Even r) (hr0 : 0 < r) (ha : 2 ≤ a) :
    (2 * a - 1) ^ r * (B r a * B r (a - 1)) ≤
      B r ((2 * a - 1) ^ r) * B r ((2 * a - 1) ^ r - 1) := by
  have hm : 2 * a - 1 ≠ 0 := by omega
  rw [B_pow hm hr0]
  apply Nat.mul_le_mul_left
  have hN : 2 ≤ (2 * a - 1) ^ r - 1 + 1 := by
    have : 3 ≤ 2 * a - 1 := by omega
    have : 3 ≤ (2 * a - 1) ^ r := le_trans this (Nat.le_self_pow (by omega) _)
    omega
  have hN0 : (2 * a - 1) ^ r - 1 ≠ 0 := by omega
  have hd := key_dvd hr (by omega : 1 ≤ a)
  have hda : a ∣ (2 * a - 1) ^ r - 1 := dvd_trans (Dvd.intro _ rfl) hd
  have hdb : a - 1 ∣ (2 * a - 1) ^ r - 1 := dvd_trans (Dvd.intro_left _ rfl) hd
  have hcop : Nat.Coprime (B r a) (B r (a - 1)) :=
    Nat.Coprime.coprime_dvd_left (B_dvd_self r a)
      (Nat.Coprime.coprime_dvd_right (B_dvd_self r (a - 1)) (coprime_pred (by omega)))
  apply Nat.le_of_dvd (B_pos _ _)
  exact hcop.mul_dvd_of_dvd_of_dvd (B_dvd_B hda hN0) (B_dvd_B hdb hN0)

/-- The ladder. -/
def lad (r : ℕ) : ℕ → ℕ
  | 0 => 2
  | j + 1 => (2 * lad r j - 1) ^ r

lemma lad_ge_two {r : ℕ} (hr0 : 0 < r) : ∀ j, 2 ≤ lad r j
  | 0 => le_refl 2
  | j + 1 => by
    have ih := lad_ge_two hr0 j
    show 2 ≤ (2 * lad r j - 1) ^ r
    have : 3 ≤ 2 * lad r j - 1 := by omega
    exact le_trans (by omega) (Nat.le_self_pow (by omega) _ |>.trans' this)

lemma lad_lt_succ {r : ℕ} (hr0 : 0 < r) (j : ℕ) : lad r j < lad r (j + 1) := by
  have ih := lad_ge_two hr0 j
  show lad r j < (2 * lad r j - 1) ^ r
  have : lad r j < 2 * lad r j - 1 := by omega
  exact lt_of_lt_of_le this (Nat.le_self_pow (by omega) _)

lemma lad_succ_le {r : ℕ} (j : ℕ) : lad r (j + 1) ≤ 2 ^ r * lad r j ^ r := by
  show (2 * lad r j - 1) ^ r ≤ 2 ^ r * lad r j ^ r
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by omega) _

/-- `P j = B(a_j) B(a_j - 1)`. -/
def P (r j : ℕ) : ℕ := B r (lad r j) * B r (lad r j - 1)

lemma P_succ {r : ℕ} (hr : Even r) (hr0 : 0 < r) (j : ℕ) :
    lad r (j + 1) * P r j ≤ P r (j + 1) := by
  unfold P
  exact step hr hr0 (lad_ge_two hr0 j)

/-- Main inequality: `a_j^r ≤ 3^r 2^{r(j-1)} (B(a_j) B(a_j-1))^{r-1}` for every `j ≥ 1`. -/
theorem main_ineq {r : ℕ} (hr : Even r) (hr0 : 0 < r) :
    ∀ j, lad r (j + 1) ^ r ≤ 3 ^ r * 2 ^ (r * j) * P r (j + 1) ^ (r - 1) := by
  have hr1 : 1 ≤ r := hr0
  intro j
  induction j with
  | zero =>
    -- lad 1 = 3^r and P 1 ≥ 3^r
    have h1 : lad r 1 = 3 ^ r := by show (2 * 2 - 1) ^ r = 3 ^ r; norm_num
    have hP : 3 ^ r ≤ P r 1 := by
      have := P_succ hr hr0 0
      rw [h1] at this
      exact le_trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (B_pos _ _) (B_pos _ _))) this
    rw [h1, mul_zero, pow_zero, mul_one]
    calc (3 ^ r) ^ r = 3 ^ r * (3 ^ r) ^ (r - 1) := by
            rw [← pow_succ']; congr 1; omega
      _ ≤ 3 ^ r * P r 1 ^ (r - 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP _)
  | succ j ih =>
    have hstep := P_succ hr hr0 (j + 1)
    have hgrow := lad_succ_le (r := r) (j + 1)
    -- P_{j+2}^{r-1} ≥ lad_{j+2}^{r-1} P_{j+1}^{r-1}
    have hpow : (lad r (j + 2) * P r (j + 1)) ^ (r - 1) ≤ P r (j + 2) ^ (r - 1) :=
      Nat.pow_le_pow_left hstep _
    rw [mul_pow] at hpow
    calc lad r (j + 2) ^ r = lad r (j + 2) * lad r (j + 2) ^ (r - 1) := by
            rw [← pow_succ']; congr 1; omega
      _ ≤ (2 ^ r * lad r (j + 1) ^ r) * lad r (j + 2) ^ (r - 1) := Nat.mul_le_mul_right _ hgrow
      _ ≤ (2 ^ r * (3 ^ r * 2 ^ (r * j) * P r (j + 1) ^ (r - 1))) * lad r (j + 2) ^ (r - 1) := by
            apply Nat.mul_le_mul_right; exact Nat.mul_le_mul_left _ ih
      _ = 3 ^ r * 2 ^ (r * (j + 1)) * (lad r (j + 2) ^ (r - 1) * P r (j + 1) ^ (r - 1)) := by
            rw [mul_add, mul_one, pow_add]; ring
      _ ≤ 3 ^ r * 2 ^ (r * (j + 1)) * P r (j + 2) ^ (r - 1) := Nat.mul_le_mul_left _ hpow

/-- Growth: `2^(r^j) ≤ a_j`, so `j ≤ log_r log_2 a_j`. -/
lemma lad_ge_pow {r : ℕ} (hr0 : 0 < r) : ∀ j, 2 ^ (r ^ j) ≤ lad r j
  | 0 => by simp [lad]
  | j + 1 => by
    have ih := lad_ge_pow hr0 j
    have h2 := lad_ge_two hr0 j
    show 2 ^ (r ^ (j + 1)) ≤ (2 * lad r j - 1) ^ r
    calc 2 ^ (r ^ (j + 1)) = (2 ^ (r ^ j)) ^ r := by rw [← pow_mul, pow_succ]
      _ ≤ lad r j ^ r := Nat.pow_le_pow_left ih _
      _ ≤ (2 * lad r j - 1) ^ r := Nat.pow_le_pow_left (by omega) _

end RFullLadder

/-! Sanity checks and axiom audit. -/
example : RFullLadder.lad 4 1 = 81 := by decide
example : RFullLadder.lad 2 2 = 289 := by decide
#print axioms RFullLadder.step
#print axioms RFullLadder.main_ineq
#print axioms RFullLadder.lad_lt_succ
#print axioms RFullLadder.lad_ge_pow
