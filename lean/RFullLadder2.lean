import Mathlib

/-!
# Refinement for even r ≥ 4: the ratio to n^{r/(r-1)} is unbounded

Ladder started at `a₀ = 2^r + 1`: `a_{j+1} = (2 a_j - 1)^r`. Every `a_j` is odd and `2^r ∣ a_j - 1`,
so the extra factor 4 in `4 a (a-1) ∣ (2a-1)^r - 1` lands in the r-full part. Result:
`a_j^r * 2^{(r-2) j} ≤ (2^r+1)^r * (B r a_j * B r (a_j - 1))^{r-1}` for every `j`.
-/

namespace RFullLadder2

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

lemma B_pow {r m : ℕ} (hm : m ≠ 0) : B r (m ^ r) = m ^ r := by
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

/-- If `2^r ∣ x` with `x ≠ 0` and `r ≥ 1`, then `B r (4 x) = 4 B r x`. -/
lemma B_four_mul {r x : ℕ} (hr : 1 ≤ r) (hx : x ≠ 0) (h2 : 2 ^ r ∣ x) : B r (4 * x) = 4 * B r x := by
  have h4 : (4:ℕ).factorization = Finsupp.single 2 2 := by
    rw [show (4:ℕ) = 2 ^ 2 by norm_num, Nat.factorization_pow, Nat.prime_two.factorization]
    simp
  have hf : (4 * x).factorization = Finsupp.single 2 2 + x.factorization := by
    rw [Nat.factorization_mul (by norm_num) hx, h4]
  have hfp : ∀ p, (4 * x).factorization p = (if p = 2 then 2 else 0) + x.factorization p := by
    intro p
    rw [hf, Finsupp.add_apply, Finsupp.single_apply]
    by_cases h : p = 2
    · subst h; simp
    · simp [h, Ne.symm h]
  have hv : r ≤ x.factorization 2 := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hx).mp h2
  have hS : (4 * x).factorization.support.filter (fun i => r ≤ (4 * x).factorization i) =
      x.factorization.support.filter (fun i => r ≤ x.factorization i) := by
    ext p
    simp only [Finset.mem_filter, Finsupp.mem_support_iff, hfp]
    by_cases h : p = 2
    · subst h; simp only [if_true]; constructor <;> intro _ <;> omega
    · simp only [h, if_false, zero_add]
  have h2S : (2:ℕ) ∈ x.factorization.support.filter (fun i => r ≤ x.factorization i) := by
    rw [Finset.mem_filter, Finsupp.mem_support_iff]
    exact ⟨by omega, hv⟩
  unfold B
  rw [hS]
  have hterm : ∀ p ∈ x.factorization.support.filter (fun i => r ≤ x.factorization i),
      p ^ (4 * x).factorization p = p ^ (if p = 2 then 2 else 0) * p ^ x.factorization p := by
    intro p _
    rw [hfp, pow_add]
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
  rw [Finset.prod_eq_single (2:ℕ) (fun b _ hb => by simp [hb]) (fun h => absurd h2S h)]
  norm_num

/-- `4 a (a-1) ∣ (2a-1)^r - 1` for even `r`, `a ≥ 1`. -/
lemma key_dvd4 {r a : ℕ} (hr : Even r) (ha : 1 ≤ a) : 4 * (a * (a - 1)) ∣ (2 * a - 1) ^ r - 1 := by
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
  rw [one_pow, hsq] at h1
  rw [hpow]
  exact h1

/-- Step with the 2-adic gain. -/
theorem step4 {r a : ℕ} (hr : Even r) (hr0 : 0 < r) (ha : 2 ≤ a) (hodd : Odd a)
    (h2 : 2 ^ r ∣ a - 1) :
    4 * ((2 * a - 1) ^ r * (B r a * B r (a - 1))) ≤
      B r ((2 * a - 1) ^ r) * B r ((2 * a - 1) ^ r - 1) := by
  have hm : 2 * a - 1 ≠ 0 := by omega
  rw [B_pow hm]
  have hN0 : (2 * a - 1) ^ r - 1 ≠ 0 := by
    have : 3 ≤ 2 * a - 1 := by omega
    have : 3 ≤ (2 * a - 1) ^ r := le_trans this (Nat.le_self_pow (by omega) _)
    omega
  have hd := key_dvd4 hr (by omega : 1 ≤ a)
  have hda : a ∣ (2 * a - 1) ^ r - 1 :=
    dvd_trans ⟨4 * (a - 1), by ring⟩ hd
  have hdb : 4 * (a - 1) ∣ (2 * a - 1) ^ r - 1 :=
    dvd_trans ⟨a, by ring⟩ hd
  have hx : a - 1 ≠ 0 := by omega
  have hB4 : B r (4 * (a - 1)) = 4 * B r (a - 1) := B_four_mul hr0 hx h2
  have hcopA : Nat.Coprime a (4 * (a - 1)) := by
    apply Nat.Coprime.mul_right
    · have : Nat.Coprime a 2 := Nat.coprime_two_right.mpr hodd
      simpa [show (4:ℕ) = 2 ^ 2 by norm_num] using this.pow_right 2
    · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
      rw [show b + 1 - 1 = b by omega, add_comm]
      exact Nat.coprime_add_self_left.mpr (Nat.coprime_one_left b)
  have hcop : Nat.Coprime (B r a) (B r (4 * (a - 1))) :=
    Nat.Coprime.coprime_dvd_left (B_dvd_self r a)
      (Nat.Coprime.coprime_dvd_right (B_dvd_self r _) hcopA)
  have hdiv : B r a * B r (4 * (a - 1)) ∣ B r ((2 * a - 1) ^ r - 1) :=
    hcop.mul_dvd_of_dvd_of_dvd (B_dvd_B hda hN0) (B_dvd_B hdb hN0)
  rw [hB4] at hdiv
  have hle := Nat.le_of_dvd (B_pos _ _) hdiv
  calc 4 * ((2 * a - 1) ^ r * (B r a * B r (a - 1)))
      = (2 * a - 1) ^ r * (B r a * (4 * B r (a - 1))) := by ring
    _ ≤ (2 * a - 1) ^ r * B r ((2 * a - 1) ^ r - 1) := Nat.mul_le_mul_left _ hle

/-- The ladder started at `2^r + 1`. -/
def lad (r : ℕ) : ℕ → ℕ
  | 0 => 2 ^ r + 1
  | j + 1 => (2 * lad r j - 1) ^ r

lemma lad_ge_two {r : ℕ} (hr0 : 0 < r) : ∀ j, 2 ≤ lad r j
  | 0 => by show 2 ≤ 2 ^ r + 1; have := Nat.one_le_two_pow (n := r); omega
  | j + 1 => by
    have ih := lad_ge_two hr0 j
    show 2 ≤ (2 * lad r j - 1) ^ r
    have : 3 ≤ 2 * lad r j - 1 := by omega
    exact le_trans (by omega) (Nat.le_self_pow (by omega) _ |>.trans' this)

lemma lad_odd {r : ℕ} (hr0 : 0 < r) : ∀ j, Odd (lad r j)
  | 0 => by
    show Odd (2 ^ r + 1)
    exact Even.add_one ((Nat.even_pow' (by omega)).mpr even_two)
  | j + 1 => by
    show Odd ((2 * lad r j - 1) ^ r)
    have h := lad_ge_two hr0 j
    apply Odd.pow
    exact ⟨lad r j - 1, by omega⟩

lemma lad_two_adic {r : ℕ} (hr : Even r) (hr0 : 0 < r) : ∀ j, 2 ^ r ∣ lad r j - 1
  | 0 => by show 2 ^ r ∣ 2 ^ r + 1 - 1; simp
  | j + 1 => by
    have ih := lad_two_adic hr hr0 j
    have h := lad_ge_two hr0 j
    have hd := key_dvd4 hr (by omega : 1 ≤ lad r j)
    exact dvd_trans ih (dvd_trans ⟨4 * lad r j, by ring⟩ hd)

lemma lad_succ_le {r : ℕ} (j : ℕ) : lad r (j + 1) ≤ 2 ^ r * lad r j ^ r := by
  show (2 * lad r j - 1) ^ r ≤ 2 ^ r * lad r j ^ r
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by omega) _

def P (r j : ℕ) : ℕ := B r (lad r j) * B r (lad r j - 1)

lemma P_succ {r : ℕ} (hr : Even r) (hr0 : 0 < r) (j : ℕ) :
    4 * (lad r (j + 1) * P r j) ≤ P r (j + 1) := by
  unfold P
  exact step4 hr hr0 (lad_ge_two hr0 j) (lad_odd hr0 j) (lad_two_adic hr hr0 j)

/-- Main refined inequality: `a_j^r · 2^{(r-2) j} ≤ (2^r+1)^r · (B(a_j) B(a_j - 1))^{r-1}`. -/
theorem main_ineq2 {r : ℕ} (hr : Even r) (hr0 : 0 < r) :
    ∀ j, lad r j ^ r * 2 ^ ((r - 2) * j) ≤ (2 ^ r + 1) ^ r * P r j ^ (r - 1) := by
  have hr2 : 2 ≤ r := by obtain ⟨k, hk⟩ := hr; omega
  intro j
  induction j with
  | zero =>
    simp only [mul_zero, pow_zero, mul_one]
    show (2 ^ r + 1) ^ r ≤ (2 ^ r + 1) ^ r * P r 0 ^ (r - 1)
    exact Nat.le_mul_of_pos_right _ (pow_pos (Nat.mul_pos (B_pos _ _) (B_pos _ _)) _)
  | succ j ih =>
    have hstep := P_succ hr hr0 j
    have hgrow := lad_succ_le (r := r) j
    have hpow : (4 * (lad r (j + 1) * P r j)) ^ (r - 1) ≤ P r (j + 1) ^ (r - 1) :=
      Nat.pow_le_pow_left hstep _
    have h44 : (4:ℕ) ^ (r - 1) = 2 ^ r * 2 ^ (r - 2) := by
      rw [show (4:ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; congr 1; omega
    calc lad r (j + 1) ^ r * 2 ^ ((r - 2) * (j + 1))
        = lad r (j + 1) * lad r (j + 1) ^ (r - 1) * (2 ^ ((r - 2) * j) * 2 ^ (r - 2)) := by
          rw [← pow_succ', show r - 1 + 1 = r by omega, mul_add, mul_one, pow_add]
      _ ≤ (2 ^ r * lad r j ^ r) * lad r (j + 1) ^ (r - 1) * (2 ^ ((r - 2) * j) * 2 ^ (r - 2)) := by
          apply Nat.mul_le_mul_right; exact Nat.mul_le_mul_right _ hgrow
      _ = (lad r j ^ r * 2 ^ ((r - 2) * j)) * (2 ^ r * 2 ^ (r - 2)) * lad r (j + 1) ^ (r - 1) := by
          ring
      _ ≤ ((2 ^ r + 1) ^ r * P r j ^ (r - 1)) * (2 ^ r * 2 ^ (r - 2)) * lad r (j + 1) ^ (r - 1) := by
          apply Nat.mul_le_mul_right; exact Nat.mul_le_mul_right _ ih
      _ = (2 ^ r + 1) ^ r * (4 * (lad r (j + 1) * P r j)) ^ (r - 1) := by
          rw [mul_pow, mul_pow, h44]; ring
      _ ≤ (2 ^ r + 1) ^ r * P r (j + 1) ^ (r - 1) := Nat.mul_le_mul_left _ hpow

end RFullLadder2

#print axioms RFullLadder2.B_four_mul
#print axioms RFullLadder2.step4
#print axioms RFullLadder2.main_ineq2
