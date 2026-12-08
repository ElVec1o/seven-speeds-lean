import LRSpectrumFull.Sext6.K7B.Label
import LRSpectrumFull.Sext7.GridTime
import LRSpectrumFull.Sext7.WTab

/-
# Sext7.Mixed: the aligned-lists / mixed-stage soundness for seven speeds

* `rows_and_zero` (E1 form): no real time.  From `ML v <= 1/8`, `K7B.L1_8` at the modulus `q p` and the CRT time of
  `grid_time`, every grid point `(k, t)` has a speed with `8 * bdist (q p) (...) <= q p`; the table bit is the strict
  far indicator `q p < 8 * min r (q p - r)`, i.e. the exact negation, so the AND of the rows is zero.
* `mixed7_sound` (E2 form): hypotheses `(exists i, not 2 | v i)` and `(exists i, not 3 | v i)` instead of primitivity.
  Given a rep `xs` with `repOKA shapesN = true`, tables checked, and a label `(u, sigma, eps)` at the prime `p`
  (`p | eps_m v(sigma m) - u xs_m`), conclude `xs in shapesN` and a global sign `s` with
  `6 | eps_m v(sigma m) - s xs_m`.
-/
namespace LRSpectrumFull
namespace Sext7
open Sext6 K7B

theorem far_false (a MM : ℕ) (hMM : 0 < MM) (h : 8 * bdist MM (a : ℤ) ≤ (MM : ℤ)) :
    ¬ (MM < 8 * min (a % MM) (MM - a % MM)) := by
  unfold bdist at h
  have e : ((a : ℤ) % (MM : ℤ)) = ((a % MM : ℕ) : ℤ) := by norm_cast
  rw [e] at h
  have hle : a % MM ≤ MM := (Nat.mod_lt a hMM).le
  generalize a % MM = r at h hle
  intro hlt
  omega

theorem rows_and_zero (v : Fin 7 → ℤ) (hML : ML v ≤ 1 / 8) (p q n WT : ℕ) (hp : p.Prime) (hq : 0 < q)
    (hpq : Nat.Coprime p q) (hR : wtOKs p q WT 0 (n + 1) = true)
    (xs cs : List ℕ) (hxl : xs.length = 7) (hcl : cs.length = 7) (hxn : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ n)
    (hcq : ∀ c ∈ cs, c < q)
    (u : ℤ) (hu : ¬ (p : ℤ) ∣ u) (σ : Equiv.Perm (Fin 7)) (ε : Fin 7 → ℤ) (hε : ∀ m, ε m = 1 ∨ ε m = -1)
    (hlab : ∀ m : Fin 7, (p : ℤ) ∣ ε m * v (σ m) - u * ((xs.getD m 0 : ℕ) : ℤ))
    (hcm : ∀ m : Fin 7, (q : ℤ) ∣ ε m * v (σ m) - ((cs.getD m 0 : ℕ) : ℤ)) :
    accL WT (q * p) q xs cs ((1 <<< (q * p)) - 1) = 0 := by
  have hp0 : 0 < p := hp.pos
  have hN : 0 < q * p := Nat.mul_pos hq hp0
  apply Nat.eq_of_testBit_eq
  intro j
  rw [accL_testBit, Nat.zero_testBit, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases hj : j < q * p
  swap
  · simp [hj]
  simp only [hj, decide_true, Bool.true_and]
  -- grid point (k, t)
  set k := j / p with hk
  set t := j % p with ht
  have hjkt : j = k * p + t := by rw [hk, ht, mul_comm]; exact (Nat.div_add_mod j p).symm
  have hkq : k < q := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj)
  have htp : t < p := Nat.mod_lt _ hp0
  obtain ⟨Mt, hMt⟩ := grid_time p q hp hq hpq u hu k t
  obtain ⟨i, hi⟩ := L1_8 v hML (q * p) hN Mt
  obtain ⟨m, hm⟩ : ∃ m : Fin 7, σ m = i := ⟨σ.symm i, by simp⟩
  have hxm1 : (m : ℕ) < xs.length := by rw [hxl]; exact m.isLt
  have hcm1 : (m : ℕ) < cs.length := by rw [hcl]; exact m.isLt
  set xn : ℕ := xs.getD m 0 with hxn'
  set cn : ℕ := cs.getD m 0 with hcn'
  have hxmem : xn ∈ xs := by rw [hxn', getD_eq_get xs 0 m hxm1]; exact List.getElem_mem hxm1
  have hcmem : cn ∈ cs := by rw [hcn', getD_eq_get cs 0 m hcm1]; exact List.getElem_mem hcm1
  have hdiv := hMt (ε m * v (σ m)) (xn : ℤ) (cn : ℤ) (hlab m) (hcm m)
  -- the folded distance of the grid integer
  have hb1 : bdist (q * p) (ε m * v (σ m) * Mt) = bdist (q * p) (v i * Mt) := by
    rw [mul_assoc, hm]; exact bdist_sign (q * p) hN (ε m) _ (hε m)
  have hb2 := bdist_dvd (q * p) _ _ hdiv
  have hX : ((q : ℤ) * (xn : ℤ) * (t : ℤ) + (p : ℤ) * (cn : ℤ) * (k : ℤ)) =
      ((q * xn * t + p * cn * k : ℕ) : ℤ) := by push_cast; ring
  rw [hX] at hb2
  have hfar := far_false (q * xn * t + p * cn * k) (q * p) hN (by
    have h1 : 8 * bdist (q * p) (((q * xn * t + p * cn * k : ℕ)) : ℤ) ≤ ((q * p : ℕ) : ℤ) := by
      rw [← hb2, hb1]; exact hi
    exact h1)
  have hsem := wtab_sem p q n WT hR xn cn k t (hxn xn hxmem).2 (hcq cn hcmem) hkq htp
  have hbit : (wrow WT (q * p) q xn cn).testBit (k * p + t) = false := by
    rw [hsem]
    have h1 : decide (1 ≤ xn) = true := by simpa using (hxn xn hxmem).1
    have h2 : wExp p q xn cn k t = false := by
      unfold wExp
      simp only [decide_eq_false_iff_not]
      have := hfar
      intro hh
      apply this
      simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hh
    rw [h1, h2]; rfl
  have hmz : (xn, cn) ∈ xs.zip cs := by
    rw [hxn', hcn', getD_eq_get xs 0 m hxm1, getD_eq_get cs 0 m hcm1]
    exact List.mem_iff_getElem.2 ⟨m, by simp [List.length_zip, hxl, hcl], by simp [List.getElem_zip]⟩
  have hnall : (xs.zip cs).all (fun xc => (wrow WT (q * p) q xc.1 xc.2).testBit j) = false := by
    by_contra hcon
    have hcon' : (xs.zip cs).all (fun xc => (wrow WT (q * p) q xc.1 xc.2).testBit j) = true := by simpa using hcon
    have := (List.all_eq_true.1 hcon') (xn, cn) hmz
    rw [hjkt] at this
    simp only at this
    rw [hbit] at this
    exact absurd this (by simp)
  rw [hnall]

/-- helper: the residue list of a vector of integers mod `q`. -/
theorem emod_dvd' (z : ℤ) (q : ℕ) : (q : ℤ) ∣ z - z % (q : ℤ) := ⟨z / q, by rw [Int.emod_def]; ring⟩

theorem toNat_emod' (z : ℤ) (q : ℕ) (hq : 0 < q) : (((z % (q : ℤ)).toNat : ℕ) : ℤ) = z % (q : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hq.ne'))

theorem toNat_emod_lt (z : ℤ) (q : ℕ) (hq : 0 < q) : (z % (q : ℤ)).toNat < q := by
  have h1 := Int.emod_lt_of_pos z (show (0 : ℤ) < q by exact_mod_cast hq)
  have h2 := Int.emod_nonneg z (show (q : ℤ) ≠ 0 by exact_mod_cast hq.ne')
  omega

theorem getD_map_eq (f : ℕ → ℕ) (xs : List ℕ) (m : ℕ) (hm : m < xs.length) :
    (xs.map f).getD m 0 = f (xs.getD m 0) := by
  rw [getD_eq_get (xs.map f) 0 m (by simpa using hm), getD_eq_get xs 0 m hm, List.getElem_map]

theorem mixed7_sound (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (WT2 WT3 WT6 : ℕ)
    (h2 : wtOKs p 2 WT2 0 ((p - 1) / 2 + 1) = true)
    (h3 : wtOKs p 3 WT3 0 ((p - 1) / 2 + 1) = true)
    (h6 : wtOKs p 6 WT6 0 ((p - 1) / 2 + 1) = true)
    (xs : List ℕ) (hxl : xs.length = 7) (hxn : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ (p - 1) / 2)
    (hrep : repOKA shapesN p WT2 WT3 WT6 xs = true)
    (v : Fin 7 → ℤ) (hML : ML v ≤ 1 / 8) (hv2 : ∃ i, ¬ (2 : ℤ) ∣ v i) (hv3 : ∃ i, ¬ (3 : ℤ) ∣ v i)
    (u : ℤ) (hu : ¬ (p : ℤ) ∣ u) (σ : Equiv.Perm (Fin 7)) (ε : Fin 7 → ℤ)
    (hε : ∀ m, ε m = 1 ∨ ε m = -1)
    (hlab : ∀ m : Fin 7, (p : ℤ) ∣ ε m * v (σ m) - u * ((xs.getD m 0 : ℕ) : ℤ)) :
    xs ∈ shapesN ∧ ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ∀ m : Fin 7, (6 : ℤ) ∣ ε m * v (σ m) - s * ((xs.getD m 0 : ℕ) : ℤ) := by
  have hpc : ∀ q : ℕ, 0 < q → q < p → Nat.Coprime p q := fun q hq hqp =>
    (Nat.Prime.coprime_iff_not_dvd hp).2 (fun h => absurd (Nat.le_of_dvd hq h) (by omega))
  have hc2 := hpc 2 (by norm_num) (by omega)
  have hc3 := hpc 3 (by norm_num) (by omega)
  have hc6 : Nat.Coprime p 6 := by simpa using Nat.Coprime.mul_right hc2 hc3
  -- w m = eps m * v (sigma m) and its residues, kept opaque
  obtain ⟨w, hw⟩ : ∃ w : Fin 7 → ℤ, ∀ m, w m = ε m * v (σ m) := ⟨fun m => ε m * v (σ m), fun _ => rfl⟩
  obtain ⟨cq, hcq⟩ : ∃ cq : ℕ → Fin 7 → ℕ, ∀ q m, cq q m = (w m % (q : ℤ)).toNat :=
    ⟨fun q m => (w m % (q : ℤ)).toNat, fun _ _ => rfl⟩
  have cs_len : ∀ q : ℕ, (List.ofFn (cq q)).length = 7 := fun q => List.length_ofFn
  have cs_lt : ∀ q : ℕ, 0 < q → ∀ c ∈ List.ofFn (cq q), c < q := by
    intro q hq c hc
    obtain ⟨m, rfl⟩ := List.mem_ofFn.1 hc
    rw [hcq]
    exact toNat_emod_lt _ q hq
  have cs_get : ∀ (q : ℕ) (m : Fin 7), (List.ofFn (cq q)).getD m 0 = cq q m := by
    intro q m
    have hm : (m : ℕ) < (List.ofFn (cq q)).length := by rw [cs_len]; exact m.isLt
    rw [getD_eq_get _ _ _ hm, List.getElem_ofFn]
  have cs_dvd : ∀ q : ℕ, 0 < q → ∀ m : Fin 7,
      (q : ℤ) ∣ ε m * v (σ m) - (((List.ofFn (cq q)).getD m 0 : ℕ) : ℤ) := by
    intro q hq m
    rw [cs_get, hcq, toNat_emod' _ q hq, ← hw m]
    exact emod_dvd' _ q
  -- nonzero codes
  have code_ne : ∀ q : ℕ, 0 < q → (∃ i, ¬ (q : ℤ) ∣ v i) → codeL q (List.ofFn (cq q)) ≠ 0 := by
    intro q hq ⟨i, hi⟩ h0
    have h1 := codeL_zero q hq _ h0 (cq q (σ.symm i)) (List.mem_ofFn.2 ⟨_, rfl⟩)
    have hnd : ¬ (q : ℤ) ∣ w (σ.symm i) := by
      rw [hw, Equiv.apply_symm_apply]
      rcases hε (σ.symm i) with h | h <;> rw [h]
      · simpa using hi
      · simpa using hi
    rw [hcq] at h1
    have h2 : w (σ.symm i) % (q : ℤ) = 0 := by
      have := Int.emod_nonneg (w (σ.symm i)) (show (q : ℤ) ≠ 0 by exact_mod_cast hq.ne')
      omega
    exact hnd (Int.dvd_of_emod_eq_zero h2)
  have hcode2 : codeL 2 (List.ofFn (cq 2)) ≠ 0 := code_ne 2 (by norm_num) (by simpa using hv2)
  have hcode3 : codeL 3 (List.ofFn (cq 3)) ≠ 0 := code_ne 3 (by norm_num) (by simpa using hv3)
  -- zero ANDs and survivors at q = 2, 3
  have hacc2 := rows_and_zero v hML p 2 ((p - 1) / 2) WT2 hp (by norm_num) hc2 h2 xs _ hxl (cs_len 2) hxn
    (cs_lt 2 (by norm_num)) u hu σ ε hε hlab (cs_dvd 2 (by norm_num))
  have hacc3 := rows_and_zero v hML p 3 ((p - 1) / 2) WT3 hp (by norm_num) hc3 h3 xs _ hxl (cs_len 3) hxn
    (cs_lt 3 (by norm_num)) u hu σ ε hε hlab (cs_dvd 3 (by norm_num))
  have hs2 := surv_complete WT2 (2 * p) 2 xs _ (by rw [hxl, cs_len]) (cs_lt 2 (by norm_num)) hacc2 hcode2
  have hs3 := surv_complete WT3 (3 * p) 3 xs _ (by rw [hxl, cs_len]) (cs_lt 3 (by norm_num)) hacc3 hcode3
  -- the combined vector on the 6p grid
  obtain ⟨a, ha⟩ : ∃ a, a = codeL 2 (List.ofFn (cq 2)) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = codeL 3 (List.ofFn (cq 3)) := ⟨_, rfl⟩
  rw [← ha] at hs2
  rw [← hb] at hs3
  have hdig2 : ∀ m : Fin 7, dig 2 a m = cq 2 m := fun m => by
    rw [ha, dig_codeL 2 _ m (cs_lt 2 (by norm_num)) (by rw [cs_len]; exact m.isLt), cs_get]
  have hdig3 : ∀ m : Fin 7, dig 3 b m = cq 3 m := fun m => by
    rw [hb, dig_codeL 3 _ m (cs_lt 3 (by norm_num)) (by rw [cs_len]; exact m.isLt), cs_get]
  have hcv_len : (cvec a b).length = 7 := by simp [cvec]
  have hcv_lt : ∀ c ∈ cvec a b, c < 6 := by
    intro c hc
    simp only [cvec, List.mem_map] at hc
    obtain ⟨i, _, rfl⟩ := hc
    exact Nat.mod_lt _ (by norm_num)
  have hcv_get : ∀ m : Fin 7, (cvec a b).getD m 0 = (3 * cq 2 m + 4 * cq 3 m) % 6 := by
    intro m
    rw [cvec_getD a b m m.isLt, hdig2, hdig3]
  have hcv_dvd : ∀ m : Fin 7, (6 : ℤ) ∣ ε m * v (σ m) - (((cvec a b).getD m 0 : ℕ) : ℤ) := by
    intro m
    rw [hcv_get, ← hw m]
    have e2 := toNat_emod' (w m) 2 (by norm_num)
    have e3 := toNat_emod' (w m) 3 (by norm_num)
    rw [← hcq] at e2 e3
    generalize w m = z at e2 e3 ⊢
    generalize cq 2 m = c2 at e2 ⊢
    generalize cq 3 m = c3 at e3 ⊢
    push_cast at e2 e3 ⊢
    omega
  have hacc6 := rows_and_zero v hML p 6 ((p - 1) / 2) WT6 hp (by norm_num) hc6 h6 xs _ hxl hcv_len hxn
    hcv_lt u hu σ ε hε hlab hcv_dvd
  -- unpack the checker
  have hrep' := hrep
  unfold repOKA at hrep'
  have hall := (List.all_eq_true.1 hrep') a hs2
  have hall' := (List.all_eq_true.1 hall) b hs3
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, decide_eq_true_eq] at hall'
  rcases hall' with hne | ⟨hshape, hal⟩
  · exact absurd hacc6 hne
  refine ⟨hshape, ?_⟩
  have hxm : ∀ m : Fin 7, (m : ℕ) < xs.length := fun m => by rw [hxl]; exact m.isLt
  simp only [alignedB, Bool.or_eq_true, beq_iff_eq] at hal
  rcases hal with he | he
  · refine ⟨1, Or.inl rfl, fun m => ?_⟩
    have h := hcv_dvd m
    have e : (cvec a b).getD m 0 = xs.getD m 0 % 6 := by
      rw [he, getD_map_eq _ xs m (hxm m)]
    rw [e] at h
    generalize xs.getD m 0 = x at h ⊢
    generalize ε m * v (σ m) = z at h ⊢
    omega
  · refine ⟨-1, Or.inr rfl, fun m => ?_⟩
    have h := hcv_dvd m
    have e : (cvec a b).getD m 0 = (6 - xs.getD m 0 % 6) % 6 := by
      rw [he, getD_map_eq _ xs m (hxm m)]
    rw [e] at h
    generalize xs.getD m 0 = x at h ⊢
    generalize ε m * v (σ m) = z at h ⊢
    omega

end Sext7
end LRSpectrumFull
