import Mathlib

/-!
# Odd r: an "alternating ladder" for r-full parts of long blocks (Theorem B, core)

`B r n` is the r-full part of `n` (same definition as `Erdos367.B` in formal-conjectures and as
`RFullLadder.B` in `Erdos-powerful-cluster/lean`).

Ladder (alternating scheme): `N 0 = 2`, `N (j+1) = (2 (N j + s j) - 1)^r` with `s j = j % 2`.
Offsets: `off i J` is the position, relative to `N J`, of the member that carries `N i`:
`off i i = 0`, `off i (J+1) = (2 (off i J - s J) + 1)^r` for `i ≤ J`.

Main statements (odd `r`):
* `key_odd`     : `(t + c) ∣ (2t - 1)^r + (2c + 1)^r` in `ℤ`;
* `ladder_dvd`  : `N i ∣ N J + off i J` for all `i ≤ J`;
* `ladder_B`    : if `N J + off i J ≠ 0` and `1 ≤ i ≤ J` then `|N i| ≤ B r |N J + off i J|`.
-/

namespace OddLongBlock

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

/-- An r-th power dividing `m ≠ 0` is at most the r-full part of `m`. -/
lemma pow_le_B {r y m : ℕ} (hr : 0 < r) (hy : y ≠ 0) (hm : m ≠ 0) (h : y ^ r ∣ m) :
    y ^ r ≤ B r m := by
  have h1 : B r (y ^ r) ∣ B r m := B_dvd_B h hm
  rw [B_pow hy hr] at h1
  exact Nat.le_of_dvd (B_pos r m) h1

/-- Key identity: for odd `r`, `t + c` divides `(2t-1)^r + (2c+1)^r`. -/
theorem key_odd {r : ℕ} (hr : Odd r) (t c : ℤ) :
    (t + c) ∣ (2 * t - 1) ^ r + (2 * c + 1) ^ r := by
  have h1 : (2 * t - 1) + (2 * c + 1) ∣ (2 * t - 1) ^ r + (2 * c + 1) ^ r :=
    Odd.add_dvd_pow_add_pow _ _ hr
  have h2 : (2 * t - 1) + (2 * c + 1) = 2 * (t + c) := by ring
  rw [h2] at h1
  exact dvd_trans (Dvd.intro_left 2 rfl) h1

/-- The shift of the alternating scheme. -/
def s (j : ℕ) : ℤ := ((j % 2 : ℕ) : ℤ)

/-- The ladder. -/
def N (r : ℕ) : ℕ → ℤ
  | 0 => 2
  | j + 1 => (2 * (N r j + s j) - 1) ^ r

/-- Offsets of the lineages. -/
def off (r i : ℕ) : ℕ → ℤ
  | 0 => 0
  | J + 1 => if i ≤ J then (2 * (off r i J - s J) + 1) ^ r else 0

lemma off_self (r i : ℕ) : off r i i = 0 := by
  cases i with
  | zero => rfl
  | succ i => simp [off]

/-- Every lineage is carried: `N i ∣ N J + off i J` for `i ≤ J` (odd `r`). -/
theorem ladder_dvd {r : ℕ} (hr : Odd r) : ∀ J i, i ≤ J → N r i ∣ N r J + off r i J := by
  intro J
  induction J with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    subst this
    simp [off]
  | succ J ih =>
    intro i hi
    rcases Nat.lt_or_ge J i with h | h
    · have : i = J + 1 := by omega
      subst this
      rw [off_self]
      simp
    · have hoff : off r i (J + 1) = (2 * (off r i J - s J) + 1) ^ r := by
        simp [off, h]
      rw [hoff]
      show N r i ∣ (2 * (N r J + s J) - 1) ^ r + (2 * (off r i J - s J) + 1) ^ r
      have hk := key_odd hr (N r J + s J) (off r i J - s J)
      have he : N r J + s J + (off r i J - s J) = N r J + off r i J := by ring
      rw [he] at hk
      exact dvd_trans (ih i h) hk

lemma s_nonneg (j : ℕ) : 0 ≤ s j := by
  unfold s; exact Int.natCast_nonneg _

lemma N_ge_two {r : ℕ} (hr : 0 < r) : ∀ j, 2 ≤ N r j
  | 0 => le_refl 2
  | j + 1 => by
    have ih := N_ge_two hr j
    have hs := s_nonneg j
    show 2 ≤ (2 * (N r j + s j) - 1) ^ r
    have h3 : (3 : ℤ) ≤ 2 * (N r j + s j) - 1 := by linarith
    have h4 : 2 * (N r j + s j) - 1 ≤ (2 * (N r j + s j) - 1) ^ r :=
      le_self_pow₀ (by linarith) (by omega)
    linarith

/-- Each lineage member's r-full part is at least the r-th power it carries. -/
theorem ladder_B {r : ℕ} (hr : Odd r) {i J : ℕ} (hi : 1 ≤ i) (hiJ : i ≤ J)
    (hne : N r J + off r i J ≠ 0) :
    (N r i).natAbs ≤ B r (N r J + off r i J).natAbs := by
  have hr0 : 0 < r := hr.pos
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  have hdvd := ladder_dvd hr J (i' + 1) hiJ
  have hNi : N r (i' + 1) = (2 * (N r i' + s i') - 1) ^ r := rfl
  set y : ℤ := 2 * (N r i' + s i') - 1 with hy
  have hypos : 0 < y := by
    have := N_ge_two hr0 i'
    have := s_nonneg i'
    linarith
  have hyn : y.natAbs ≠ 0 := by omega
  have habs : (N r (i' + 1)).natAbs = y.natAbs ^ r := by
    rw [hNi, Int.natAbs_pow]
  rw [habs]
  apply pow_le_B hr0 hyn (Int.natAbs_ne_zero.mpr hne)
  rw [← habs]
  exact Int.natAbs_dvd_natAbs.mpr hdvd

end OddLongBlock

#print axioms OddLongBlock.key_odd
#print axioms OddLongBlock.ladder_dvd
#print axioms OddLongBlock.ladder_B
