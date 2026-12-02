import Mathlib

/-!
# Cube-full parts of two consecutive integers (r = 3): the integer core of Theorem C

`p t = -2624400 t^5 + 1822500 t^4 - 510300 t^3 + 72000 t^2 - 5120 t + 147`,
`q t = 60 t^2 - 15 t + 1`, `c t = 810 t^2 - 225 t + 16`, `rho t = 3240 t^2 - 990 t + 79`.
Key identity: `q (p t) = 4 * c t ^ 3 * q t * rho t`.
With `t_{k+1} = p t_k` and `n_k = 10^4 t_k^3 q(t_k)` (`= s(10 t_k)`, `s` = smoothstep):
`(10 t_k ∏_{j<k} c(t_j))^3 ∣ n_k` and `(10 t_k - 1)^3 ∣ n_k - 1`, hence these cubes divide the
cube-full parts `B 3 |n_k|`, `B 3 |n_k - 1|` of two consecutive positive integers.
-/

namespace CubeLadder

/-- The r-full part of `n` (same text as in `Erdos-powerful-cluster/lean/RFullLadder.lean`). -/
def B (r n : ℕ) : ℕ :=
  ∏ i ∈ n.factorization.support with r ≤ n.factorization i, i ^ n.factorization i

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

/-- If `d^3 ∣ m ≠ 0` then `d^3 ∣ B 3 m`. -/
lemma cube_dvd_B {d m : ℕ} (h : d ^ 3 ∣ m) (hm : m ≠ 0) : d ^ 3 ∣ B 3 m := by
  have hd : d ≠ 0 := by
    rintro rfl
    simp at h
    exact hm h
  have := B_dvd_B (r := 3) h hm
  rwa [B_pow hd (by norm_num)] at this

def p (t : ℤ) : ℤ := -2624400 * t ^ 5 + 1822500 * t ^ 4 - 510300 * t ^ 3 + 72000 * t ^ 2 - 5120 * t + 147
def q (t : ℤ) : ℤ := 60 * t ^ 2 - 15 * t + 1
def c (t : ℤ) : ℤ := 810 * t ^ 2 - 225 * t + 16
def rho (t : ℤ) : ℤ := 3240 * t ^ 2 - 990 * t + 79

/-- The key identity. -/
theorem ident (t : ℤ) : q (p t) = 4 * c t ^ 3 * q t * rho t := by
  unfold p q c rho; ring

/-- The sequence `t_0 = t0`, `t_{k+1} = p t_k`. -/
def seq (t0 : ℤ) : ℕ → ℤ
  | 0 => t0
  | k + 1 => p (seq t0 k)

def prodC (t0 : ℤ) (k : ℕ) : ℤ := ∏ j ∈ Finset.range k, c (seq t0 j)

theorem key_dvd (t0 : ℤ) (k : ℕ) : 4 ^ k * prodC t0 k ^ 3 ∣ q (seq t0 k) := by
  induction k with
  | zero => simp [prodC]
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨m * rho (seq t0 k), ?_⟩
    simp only [seq, prodC, Finset.prod_range_succ] at hm ⊢
    rw [ident, hm]
    ring

/-- `n t = 10^4 t^3 q t`, the value of the smoothstep `6z^5 - 15z^4 + 10z^3` at `z = 10 t`. -/
def n (t : ℤ) : ℤ := 10 ^ 4 * t ^ 3 * q t

theorem n_eq (t : ℤ) : n t = 6 * (10 * t) ^ 5 - 15 * (10 * t) ^ 4 + 10 * (10 * t) ^ 3 := by
  unfold n q; ring

theorem n_sub_one (t : ℤ) : n t - 1 = (10 * t - 1) ^ 3 * (600 * t ^ 2 + 30 * t + 1) := by
  unfold n q; ring

theorem cert0 (t0 : ℤ) (k : ℕ) : (10 * seq t0 k * prodC t0 k) ^ 3 ∣ n (seq t0 k) := by
  obtain ⟨m, hm⟩ := key_dvd t0 k
  refine ⟨10 * 4 ^ k * m, ?_⟩
  unfold n; rw [hm]; ring

theorem cert1 (t0 : ℤ) (k : ℕ) : (10 * seq t0 k - 1) ^ 3 ∣ n (seq t0 k) - 1 := by
  rw [n_sub_one]; exact dvd_mul_right _ _

lemma p_ne_zero (t : ℤ) : p t ≠ 0 := by
  have h : p t = 10 * (-262440 * t ^ 5 + 182250 * t ^ 4 - 51030 * t ^ 3 + 7200 * t ^ 2 - 512 * t + 14) + 7 := by
    unfold p; ring
  omega

lemma seq_ne_zero {t0 : ℤ} (h0 : t0 ≠ 0) (k : ℕ) : seq t0 k ≠ 0 := by
  cases k with
  | zero => exact h0
  | succ k => exact p_ne_zero _

lemma q_pos (t : ℤ) : 0 < q t := by unfold q; nlinarith [sq_nonneg (8 * t - 1)]

lemma n_ne_zero {t : ℤ} (ht : t ≠ 0) : n t ≠ 0 := by
  unfold n
  have := q_pos t
  have : t ^ 3 ≠ 0 := pow_ne_zero _ ht
  positivity

lemma n_sub_one_ne_zero (t : ℤ) : n t - 1 ≠ 0 := by
  rw [n_sub_one]
  have h1 : 10 * t - 1 ≠ 0 := by omega
  have h2 : 0 < 600 * t ^ 2 + 30 * t + 1 := by nlinarith [sq_nonneg (20 * t + 1)]
  exact mul_ne_zero (pow_ne_zero _ h1) h2.ne'

/-- Main statement: two consecutive positive integers `|n_k - 1|`, `|n_k|` whose cube-full parts
contain the cubes `(10 t_k ∏_{j<k} c(t_j))^3` and `(10 t_k - 1)^3`. -/
theorem main (t0 : ℤ) (h0 : t0 ≠ 0) (k : ℕ) :
    ((n (seq t0 k)).natAbs = (n (seq t0 k) - 1).natAbs + 1 ∨
      (n (seq t0 k) - 1).natAbs = (n (seq t0 k)).natAbs + 1) ∧
    (10 * seq t0 k * prodC t0 k).natAbs ^ 3 ∣ B 3 (n (seq t0 k)).natAbs ∧
    (10 * seq t0 k - 1).natAbs ^ 3 ∣ B 3 (n (seq t0 k) - 1).natAbs := by
  have hs := seq_ne_zero h0 k
  have hn := n_ne_zero hs
  have hn1 := n_sub_one_ne_zero (seq t0 k)
  refine ⟨by omega, ?_, ?_⟩
  · apply cube_dvd_B _ (Int.natAbs_ne_zero.mpr hn)
    rw [← Int.natAbs_pow]
    exact Int.natAbs_dvd_natAbs.mpr (cert0 t0 k)
  · apply cube_dvd_B _ (Int.natAbs_ne_zero.mpr hn1)
    rw [← Int.natAbs_pow]
    exact Int.natAbs_dvd_natAbs.mpr (cert1 t0 k)

end CubeLadder

#print axioms CubeLadder.main
#print axioms CubeLadder.ident
