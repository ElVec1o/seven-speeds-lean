import LRSpectrumFull.Sext7.Mixed

/-
# Sext7.TierA: the per-prime interface `TierA7 p` and its derivation from a certificate

`TierA7 p`: a primitive vector `v` with `ML v <= 1/8` and no speed divisible by `p` has a
signed-permutation label against one of the three shapes with a common multiplier `beta` modulo `6 p`:
`6 p | beta * v (sigma j) - eps_j * x_j`.  The statement does not mention the lift (`Sext7.Lift`), which uses
this form as its hypothesis `hβ` (`Mod = 6 p`).

* `tierA7_of_clean`: `CleanPrime7 p R` + `repsOK` + the three table range checks + `repOKA` for every rep
  give `TierA7 p`.  Proof: `K7B.label7_of_clean` (label mod `p`), `Sext7.mixed7_sound` (shape and sign mod 6),
  `crt_two` (`beta = u^-1 mod p`, `beta = s mod 6`), `IsCoprime.mul_dvd`.
* `tierA7_of_cert`: the same from the raw search certificate (`K7B.chk7_sound_split_std`).

The shape list `shapes7` is defined here; `shapes7_of_shapesN` ties it to `K7B.shapesN`.
-/
namespace LRSpectrumFull
namespace Sext7
open Sext6 K7B KC

def shapes7 : List (List ℤ) := [[1, 2, 3, 4, 5, 6, 7], [1, 2, 3, 4, 5, 7, 12], [1, 4, 5, 6, 7, 11, 13]]

def TierA7 (p : ℕ) : Prop :=
  ∀ v : Fin 7 → ℤ, Sext6.Primitive v → ML v ≤ 1 / 8 → (∀ i, ¬ (p : ℤ) ∣ v i) →
    ∃ x ∈ shapes7, ∃ (σ : Equiv.Perm (Fin 7)) (ε : Fin 7 → ℤ) (β : ℤ),
      (∀ j, ε j = 1 ∨ ε j = -1) ∧ ∀ j : Fin 7, ((6 * p : ℕ) : ℤ) ∣ β * v (σ j) - ε j * x.getD j 0

theorem shapes7_of_shapesN (xs : List ℕ) (h : xs ∈ shapesN) : xs.map (fun n : ℕ => (n : ℤ)) ∈ shapes7 := by
  simp only [shapesN, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> simp [shapes7]

theorem getD_map_cast : ∀ (xs : List ℕ) (m : ℕ),
    (xs.map (fun n : ℕ => (n : ℤ))).getD m 0 = ((xs.getD m 0 : ℕ) : ℤ)
  | [], m => by simp only [List.map_nil, List.getD_nil, Nat.cast_zero]
  | x :: xs, 0 => by simp only [List.map_cons, List.getD_cons_zero]
  | x :: xs, m + 1 => by
    simp only [List.map_cons, List.getD_cons_succ]
    exact getD_map_cast xs m

theorem tierA7_of_clean (p : ℕ) (hp : p.Prime) (hp61 : 61 ≤ p) (R : List (List ℕ))
    (hR : repsOK p ((p - 1) / 2) R = true) (hclean : CleanPrime7 p R) (WT2 WT3 WT6 : ℕ)
    (h2 : wtOKs p 2 WT2 0 ((p - 1) / 2 + 1) = true)
    (h3 : wtOKs p 3 WT3 0 ((p - 1) / 2 + 1) = true)
    (h6 : wtOKs p 6 WT6 0 ((p - 1) / 2 + 1) = true)
    (hmix : ∀ j < R.length, repOKA shapesN p WT2 WT3 WT6 (R.getD j []) = true) : TierA7 p := by
  intro v hprim hML hnd
  obtain ⟨j, hj, u, σ, ε, hu, hε, hlab⟩ := label7_of_clean p hp (by omega) R hR hclean v hML hnd
  have hmem : R.getD j [] ∈ R := by rw [getD_eq_get _ _ _ hj]; exact List.getElem_mem hj
  obtain ⟨hlen, hndp, hbd⟩ := repsOK_spec p _ R hR _ hmem
  have hv2 : ∃ i, ¬ (2 : ℤ) ∣ v i := by
    by_contra hcon
    push_neg at hcon
    have := hprim 2 (fun i => by simpa using hcon i)
    omega
  have hv3 : ∃ i, ¬ (3 : ℤ) ∣ v i := by
    by_contra hcon
    push_neg at hcon
    have := hprim 3 (fun i => by simpa using hcon i)
    omega
  obtain ⟨hshape, s, hs, h6l⟩ := mixed7_sound p hp (by omega) WT2 WT3 WT6 h2 h3 h6 (R.getD j []) hlen hbd
    (hmix j hj) v hML hv2 hv3 u hu σ ε hε hlab
  -- CRT: beta = u^-1 (mod p), beta = s (mod 6)
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hcu : IsCoprime (p : ℤ) u := hpz.coprime_iff_not_dvd.2 hu
  obtain ⟨a, ub, hab⟩ := hcu
  have hu1 : (p : ℤ) ∣ u * ub - 1 := ⟨-a, by linear_combination hab⟩
  have hcop6 : IsCoprime (p : ℤ) 6 := by
    have h2c : Nat.Coprime p 2 := (Nat.Prime.coprime_iff_not_dvd hp).2 (fun h => absurd (Nat.le_of_dvd (by norm_num) h) (by omega))
    have h3c : Nat.Coprime p 3 := (Nat.Prime.coprime_iff_not_dvd hp).2 (fun h => absurd (Nat.le_of_dvd (by norm_num) h) (by omega))
    have h6c : Nat.Coprime p 6 := by simpa using Nat.Coprime.mul_right h2c h3c
    exact_mod_cast Nat.isCoprime_iff_coprime.2 h6c
  obtain ⟨β, hβp, hβ6⟩ := crt_two (p : ℤ) 6 hcop6 ub s
  have hs2 : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  refine ⟨(R.getD j []).map (fun n : ℕ => (n : ℤ)), shapes7_of_shapesN _ hshape, σ, ε, β, hε, fun m => ?_⟩
  rw [getD_map_cast _ m]
  have e2 : ε m * ε m = 1 := by rcases hε m with h | h <;> rw [h] <;> norm_num
  obtain ⟨k1, hk1⟩ := hβp
  obtain ⟨k2, hk2⟩ := hlab m
  obtain ⟨k3, hk3⟩ := hu1
  obtain ⟨k4, hk4⟩ := hβ6
  obtain ⟨k5, hk5⟩ := h6l m
  have hdp : (p : ℤ) ∣ β * v (σ m) - ε m * ((R.getD j []).getD m 0 : ℕ) :=
    ⟨k1 * v (σ m) + ε m * ub * k2 + ε m * ((R.getD j []).getD m 0 : ℕ) * k3, by
      linear_combination (v (σ m)) * hk1 + (ε m * ub) * hk2 + (ε m * ((R.getD j []).getD m 0 : ℕ)) * hk3
        - (ub * v (σ m)) * e2⟩
  have hd6 : (6 : ℤ) ∣ β * v (σ m) - ε m * ((R.getD j []).getD m 0 : ℕ) :=
    ⟨k4 * v (σ m) + s * ε m * k5, by
      linear_combination (v (σ m)) * hk4 + (s * ε m) * hk5 - (s * v (σ m)) * e2
        + (ε m * ((R.getD j []).getD m 0 : ℕ)) * hs2⟩
  have h := hcop6.mul_dvd hdp hd6
  have e : ((6 * p : ℕ) : ℤ) = (p : ℤ) * 6 := by push_cast; ring
  rw [e]; exact h

theorem tierA7_of_cert (p T : ℕ) (hp : p.Prime) (hp61 : 61 ≤ p) (hp512 : p < 512) (R : List (List ℕ))
    (D : List (ℕ × ℕ × ℕ)) (hR : repsOK p ((p - 1) / 2) R = true)
    (hT : tabOK8 p ((p - 1) / 2) T (2 ^ ((p - 1) / 2 + 1)) ((p - 1) / 2 + 1) = true)
    (m d : ℕ) (hmd : m + d = 6) (L : List (ℕ × ℕ × ℕ))
    (hL : ∀ x ∈ L, dfsG (leafB7 p R D) T (2 ^ ((p - 1) / 2 + 1)) ((p - 1) / 2 + 1) m x.1 x.2.1 x.2.2 = true)
    (htop : topG (leafB7 p R D) T (2 ^ ((p - 1) / 2 + 1)) ((p - 1) / 2 + 1) m (memB L) d
      (unc0 T (2 ^ ((p - 1) / 2 + 1)) ((p - 1) / 2 + 1)) 2 2 = true)
    (WT2 WT3 WT6 : ℕ)
    (h2 : wtOKs p 2 WT2 0 ((p - 1) / 2 + 1) = true)
    (h3 : wtOKs p 3 WT3 0 ((p - 1) / 2 + 1) = true)
    (h6 : wtOKs p 6 WT6 0 ((p - 1) / 2 + 1) = true)
    (hmix : ∀ j < R.length, repOKA shapesN p WT2 WT3 WT6 (R.getD j []) = true) : TierA7 p :=
  tierA7_of_clean p hp hp61 R hR (chk7_sound_split_std p T R D hp (by omega) hp512 hT m d hmd L hL htop)
    WT2 WT3 WT6 h2 h3 h6 hmix

end Sext7
end LRSpectrumFull
