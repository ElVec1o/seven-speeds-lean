import LRSpectrumFull.Sext6.L1
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime

/-
# Sext7.Count: divisibility forced by `ML <= 1/8`, and the existence of a good prime

* `dvd_of_ML`        : seven speeds with `ML <= 1/8`: every `d` in `2..7` divides some speed
                       (the time `t = 1/d` would otherwise give every runner distance `>= 1/d > 1/8`).
* `dvd420`           : so `420 | prod v` (only `d = 3, 4, 5, 7` are used).
* `exists_good_prime`: a list `P` of distinct primes `> 7` with `28^42 < 420 * prod P`, speeds in `[1, 28^6]`:
                       some `p` in `P` divides no speed (else `420 * prod P | prod v <= 28^42`).
* `P27`, `count_P27` : the tier-A list of 27 primes `71 .. 241` and its count.
-/
namespace LRSpectrumFull
namespace Sext7

/-- `ML v <= c` gives, for every modulus `N > 0` and every `a`, a speed `i` with `bdist N (v i * a) <= c * N`. -/
theorem exists_bdist_le_of_ML {k : ℕ} (v : Fin (k + 1) → ℤ) (c : ℝ) (hML : ML v ≤ c)
    (N : ℕ) (hN : 0 < N) (a : ℤ) : ∃ i, ((Sext6.bdist N (v i * a) : ℤ) : ℝ) ≤ c * N := by
  have hgap : gap v ((a : ℝ) / N) ≤ c :=
    le_trans (le_csSup (bddAbove_range_gap v) ⟨_, rfl⟩) hML
  simp only [gap, Finset.inf'_le_iff] at hgap
  obtain ⟨i, _, hi⟩ := hgap
  refine ⟨i, ?_⟩
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have e : (v i : ℝ) * ((a : ℝ) / N) = ((v i * a : ℤ) : ℝ) / N := by push_cast; ring
  rw [e, Sext6.nearestIntDist_div_eq _ N hN, div_le_iff₀ hNR] at hi
  exact hi

theorem dvd_of_ML (v : Fin 7 → ℤ) (hML : ML v ≤ 1 / 8) (d : ℕ) (hd : 2 ≤ d) (hd7 : d ≤ 7) :
    ∃ i, (d : ℤ) ∣ v i := by
  obtain ⟨i, hi⟩ := exists_bdist_le_of_ML v (1 / 8) hML d (by omega) 1
  refine ⟨i, ?_⟩
  have hi' : 8 * Sext6.bdist d (v i * 1) ≤ (d : ℤ) := by
    have : ((8 * Sext6.bdist d (v i * 1) : ℤ) : ℝ) ≤ (d : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  rw [mul_one] at hi'
  unfold Sext6.bdist at hi'
  have hdpos : (0 : ℤ) < (d : ℤ) := by omega
  have h1 := Int.emod_nonneg (v i) hdpos.ne'
  have h2 := Int.emod_lt_of_pos (v i) hdpos
  have h3 : v i % (d : ℤ) = 0 := by
    generalize v i % (d : ℤ) = a at h1 h2 hi'
    have hd7' : (d : ℤ) ≤ 7 := by exact_mod_cast hd7
    omega
  exact Int.dvd_of_emod_eq_zero h3

theorem dvd420 (v : Fin 7 → ℤ) (hML : ML v ≤ 1 / 8) : (420 : ℤ) ∣ ∏ i, v i := by
  have h : ∀ d : ℕ, 2 ≤ d → d ≤ 7 → (d : ℤ) ∣ ∏ i, v i := by
    intro d h2 h7
    obtain ⟨i, hi⟩ := dvd_of_ML v hML d h2 h7
    exact dvd_trans hi (Finset.dvd_prod_of_mem v (Finset.mem_univ i))
  have h3 := h 3 (by norm_num) (by norm_num)
  have h4 := h 4 (by norm_num) (by norm_num)
  have h5 := h 5 (by norm_num) (by norm_num)
  have h7 := h 7 (by norm_num) (by norm_num)
  generalize ∏ i, v i = n at h3 h4 h5 h7 ⊢
  push_cast at h3 h4 h5 h7
  omega

/-- a prime `> 7` does not divide `420`. -/
theorem prime_gt7_not_dvd_420 (p : ℕ) (hp : p.Prime) (h7 : 7 < p) : ¬ p ∣ 420 := by
  intro h
  have h' : p ∣ 2 * 2 * 3 * 5 * 7 := by simpa using h
  have key : ∀ a b : ℕ, p ∣ a * b → p ∣ a ∨ p ∣ b := fun a b => (Nat.Prime.dvd_mul hp).1
  have small : ∀ q : ℕ, 0 < q → q ≤ 7 → p ∣ q → False := by
    intro q hq hq7 hd
    have := Nat.le_of_dvd hq hd
    omega
  rcases key _ _ h' with h1 | h1
  · rcases key _ _ h1 with h2 | h2
    · rcases key _ _ h2 with h3 | h3
      · rcases key _ _ h3 with h4 | h4
        · exact small 2 (by norm_num) (by norm_num) h4
        · exact small 2 (by norm_num) (by norm_num) h4
      · exact small 3 (by norm_num) (by norm_num) h3
    · exact small 5 (by norm_num) (by norm_num) h2
  · exact small 7 (by norm_num) (by norm_num) h1

theorem exists_good_prime (P : List ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 7 < p) (hnd : P.Nodup)
    (hcnt : (28 : ℕ) ^ 42 < 420 * P.prod) (v : Fin 7 → ℤ) (hpos : ∀ i, 0 < v i)
    (hbox : ∀ i, v i ≤ 28 ^ 6) (hML : ML v ≤ 1 / 8) :
    ∃ p ∈ P, ∀ i, ¬ (p : ℤ) ∣ v i := by
  by_contra hcon
  push_neg at hcon
  have hDpos : 0 < ∏ i, v i := Finset.prod_pos (fun i _ => hpos i)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = ∏ i, v i :=
    ⟨(∏ i, v i).toNat, Int.toNat_of_nonneg hDpos.le⟩
  have hpd : ∀ p ∈ P.toFinset, p ∣ n := by
    intro p hp
    rw [List.mem_toFinset] at hp
    obtain ⟨i, hi⟩ := hcon p hp
    have : (p : ℤ) ∣ (n : ℤ) := by
      rw [hn]
      exact dvd_trans hi (Finset.dvd_prod_of_mem v (Finset.mem_univ i))
    exact Int.natCast_dvd_natCast.1 this
  have hprod : (∏ p ∈ P.toFinset, p) ∣ n :=
    Finset.prod_primes_dvd n (fun p hp => (hP p (List.mem_toFinset.1 hp)).1.prime) hpd
  have h420 : 420 ∣ n := by
    have := dvd420 v hML
    rw [← hn] at this
    exact_mod_cast this
  have hcop : Nat.Coprime 420 (∏ p ∈ P.toFinset, p) := by
    apply Nat.Coprime.prod_right
    intro p hp
    obtain ⟨hpp, hp7⟩ := hP p (List.mem_toFinset.1 hp)
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hpp]
    exact prime_gt7_not_dvd_420 p hpp hp7
  have hmul : 420 * (∏ p ∈ P.toFinset, p) ∣ n :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h420 hprod
  have hnpos : 0 < n := by
    have : (0 : ℤ) < (n : ℤ) := by rw [hn]; exact hDpos
    exact_mod_cast this
  have hle : 420 * (∏ p ∈ P.toFinset, p) ≤ n := Nat.le_of_dvd hnpos hmul
  have hprodP : (∏ p ∈ P.toFinset, p) = P.prod := by
    rw [List.prod_toFinset _ hnd]
    simp
  have hn28 : n ≤ 28 ^ 42 := by
    have h1 : (n : ℤ) ≤ 28 ^ 42 := by
      rw [hn]
      calc ∏ i, v i ≤ ∏ _i : Fin 7, ((28 : ℤ) ^ 6) :=
            Finset.prod_le_prod (fun i _ => (hpos i).le) (fun i _ => hbox i)
        _ = (28 : ℤ) ^ 42 := by norm_num [Finset.prod_const]
    exact_mod_cast h1
  rw [hprodP] at hle
  exact absurd (lt_of_lt_of_le hcnt (hle.trans hn28)) (lt_irrefl _)

/-- The tier-A prime list: 27 primes from 71 to 241. -/
def P27 : List ℕ :=
  [71, 101, 103, 107, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
    199, 211, 223, 227, 229, 233, 239, 241]

theorem count_P27 : (28 : ℕ) ^ 42 < 420 * P27.prod := by
  decide +kernel

theorem P27_nodup : P27.Nodup := by
  decide +kernel

theorem P27_ge61 : ∀ p ∈ P27, 61 ≤ p := by
  decide +kernel

theorem P27_good : ∀ p ∈ P27, p.Prime ∧ 7 < p := by
  unfold P27
  simp only [List.forall_mem_cons]
  norm_num

theorem exists_good_prime_P27 (v : Fin 7 → ℤ) (hpos : ∀ i, 0 < v i)
    (hbox : ∀ i, v i ≤ 28 ^ 6) (hML : ML v ≤ 1 / 8) :
    ∃ p ∈ P27, ∀ i, ¬ (p : ℤ) ∣ v i :=
  exists_good_prime P27 P27_good P27_nodup count_P27 v hpos hbox hML

end Sext7
end LRSpectrumFull
