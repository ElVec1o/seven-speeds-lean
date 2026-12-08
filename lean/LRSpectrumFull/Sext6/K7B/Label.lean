import LRSpectrumFull.Sext6.L1
import LRSpectrumFull.Sext6.K7B.SoundP
/-
# K7B.Label: from ML <= 1/8 and `CleanPrime7` to a signed-permutation label (seven speeds)

Adapted from `Sext6.L1` (closed hitting set), `Sext6.sign_rigid` / `Sext6.L1bij` (L2.lean) and
`Sext6.hasLabel_of_clean` (PairLabel.lean).

What is proved (unconditional):
* `L1_8`, `hit8_of_ML` : seven speeds with `ML v <= 1/8` form a closed hitting set `Hit8 p` mod every `p > 0`.
* `sign_rigid_h` : two residues `x, y` with `1 <= x, y`, `2 x, 2 y < p`, that are both `+-`-related to the same
  class `a` mod a prime `p` (unit factor `u`), coincide.
* `nodupB_sound` : the Bool distinctness test of `repsOK` gives `List.Nodup`.
* `label7_of_clean` : for a prime `8 < p` with `repsOK p ((p-1)/2) R`, `CleanPrime7 p R`, `ML v <= 1/8` and `p`
  dividing no speed, there are a rep index `j`, a unit `u`, a permutation `sigma` and signs `eps` with
  `p | eps_m * v (sigma m) - u * R[j][m]` for every `m : Fin 7`.
Injectivity of `v` is not assumed: the label map is injective because the rep entries are distinct and
`sign_rigid_h` holds, hence a bijection of `Fin 7`.
-/
namespace K7B
open LRSpectrumFull LRSpectrumFull.Sext6

/-- `L1_8`: `ML v <= 1/8` gives, for every modulus `N > 0` and every `a`, a speed with `8 * bdist N (v i * a) <= N`. -/
theorem L1_8 (v : Fin 7 → ℤ) (hML : ML v ≤ 1 / 8) (N : ℕ) (hN : 0 < N) (a : ℤ) :
    ∃ i, 8 * bdist N (v i * a) ≤ N := by
  have hgap : gap v ((a : ℝ) / N) ≤ 1 / 8 :=
    le_trans (le_csSup (bddAbove_range_gap v) ⟨_, rfl⟩) hML
  simp only [gap, Finset.inf'_le_iff] at hgap
  obtain ⟨i, _, hi⟩ := hgap
  refine ⟨i, ?_⟩
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have e : (v i : ℝ) * ((a : ℝ) / N) = ((v i * a : ℤ) : ℝ) / N := by push_cast; ring
  rw [e, nearestIntDist_div_eq _ N hN, div_le_iff₀ hNR] at hi
  have : (8 : ℝ) * ((bdist N (v i * a) : ℤ) : ℝ) ≤ N := by linarith
  exact_mod_cast this

theorem hit8_of_ML (v : Fin 7 → ℤ) (hML : ML v ≤ 1 / 8) (p : ℕ) (hp : 0 < p) :
    Hit8 p (Finset.univ.image v) := by
  intro a _
  obtain ⟨i, hi⟩ := L1_8 v hML p hp a
  exact ⟨v i, Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩

theorem sign_rigid_h (p : ℕ) (hp : p.Prime) (u a x y : ℤ) (hu : ¬ (p : ℤ) ∣ u)
    (hx : 1 ≤ x ∧ 2 * x < p) (hy : 1 ≤ y ∧ 2 * y < p)
    (h1 : (p : ℤ) ∣ a - u * x ∨ (p : ℤ) ∣ a + u * x)
    (h2 : (p : ℤ) ∣ a - u * y ∨ (p : ℤ) ∣ a + u * y) : x = y := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have key : ∀ z : ℤ, (p : ℤ) ∣ u * z → |z| < p → z = 0 := by
    intro z hz hzp
    rcases hpz.dvd_or_dvd hz with h | h
    · exact absurd h hu
    · exact Int.eq_zero_of_abs_lt_dvd h hzp
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · have := key (y - x) (by
      have := dvd_sub h1 h2
      have e : a - u * x - (a - u * y) = u * (y - x) := by ring
      rwa [e] at this) (by rw [abs_lt]; constructor <;> omega)
    omega
  · have := key (x + y) (by
      have := dvd_sub h2 h1
      have e : a + u * y - (a - u * x) = u * (x + y) := by ring
      rwa [e] at this) (by rw [abs_lt]; constructor <;> omega)
    omega
  · have := key (x + y) (by
      have := dvd_sub h1 h2
      have e : a + u * x - (a - u * y) = u * (x + y) := by ring
      rwa [e] at this) (by rw [abs_lt]; constructor <;> omega)
    omega
  · have := key (x - y) (by
      have := dvd_sub h1 h2
      have e : a + u * x - (a + u * y) = u * (x - y) := by ring
      rwa [e] at this) (by rw [abs_lt]; constructor <;> omega)
    omega

theorem getD_eq_get {α : Type} (l : List α) (d : α) (n : ℕ) (hn : n < l.length) : l.getD n d = l[n] := by
  simp [List.getD_eq_getElem?_getD, hn]

theorem nodupB_sound : ∀ xs : List ℕ, nodupB xs = true → xs.Nodup := by
  intro xs
  induction xs with
  | nil => intro _; exact List.nodup_nil
  | cons x xs ih =>
    intro h
    simp [nodupB] at h
    exact List.nodup_cons.2 ⟨h.1, ih h.2⟩

theorem repsOK_spec (p h : ℕ) (R : List (List ℕ)) (hR : repsOK p h R = true) :
    ∀ xs ∈ R, xs.length = 7 ∧ xs.Nodup ∧ ∀ x ∈ xs, 1 ≤ x ∧ x ≤ h := by
  intro xs hxs
  have := List.all_eq_true.1 hR xs hxs
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨⟨h1, h2⟩, h3⟩ := this
  refine ⟨h1, nodupB_sound xs h2, fun x hx => ?_⟩
  have := List.all_eq_true.1 h3 x hx
  simpa using this

theorem label7_of_clean (p : ℕ) (hp : p.Prime) (hp8 : 8 < p) (R : List (List ℕ))
    (hR : repsOK p ((p - 1) / 2) R = true) (hclean : CleanPrime7 p R)
    (v : Fin 7 → ℤ) (hML : ML v ≤ 1 / 8) (hnd : ∀ i, ¬ (p : ℤ) ∣ v i) :
    ∃ j < R.length, ∃ (u : ℤ) (σ : Equiv.Perm (Fin 7)) (ε : Fin 7 → ℤ),
      ¬ (p : ℤ) ∣ u ∧ (∀ m, ε m = 1 ∨ ε m = -1) ∧
      ∀ m : Fin 7, (p : ℤ) ∣ ε m * v (σ m) - u * (((R.getD j []).getD m 0 : ℕ) : ℤ) := by
  have hcard : (Finset.univ.image v).card ≤ 7 := by
    calc (Finset.univ.image v).card ≤ (Finset.univ : Finset (Fin 7)).card := Finset.card_image_le
      _ = 7 := by simp
  have hnz : ∀ r ∈ Finset.univ.image v, ¬ (p : ℤ) ∣ r := by
    intro r hr
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
    exact hnd j
  obtain ⟨j, hj, u, hu, hxs⟩ := hclean _ hcard hnz (hit8_of_ML v hML p hp.pos)
  have hmem : R.getD j [] ∈ R := by
    rw [getD_eq_get _ _ _ hj]; exact List.getElem_mem hj
  obtain ⟨hlen, hndp, hbd⟩ := repsOK_spec p _ R hR _ hmem
  have hgm : ∀ m : Fin 7, (R.getD j []).getD m 0 ∈ R.getD j [] := by
    intro m
    have hm : (m : ℕ) < (R.getD j []).length := by rw [hlen]; exact m.isLt
    rw [getD_eq_get _ _ _ hm]; exact List.getElem_mem hm
  have h' : ∀ m : Fin 7, ∃ i : Fin 7,
      (p : ℤ) ∣ v i - u * (((R.getD j []).getD m 0 : ℕ) : ℤ) ∨
      (p : ℤ) ∣ v i + u * (((R.getD j []).getD m 0 : ℕ) : ℤ) := by
    intro m
    obtain ⟨r, hr, hr'⟩ := hxs _ (hgm m)
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hr
    exact ⟨i, hr'⟩
  choose i hi using h'
  have hrange : ∀ m : Fin 7, 1 ≤ (((R.getD j []).getD m 0 : ℕ) : ℤ) ∧
      2 * (((R.getD j []).getD m 0 : ℕ) : ℤ) < p := by
    intro m
    have := hbd _ (hgm m)
    omega
  have hinj : Function.Injective i := by
    intro m m' hmm
    have hk := hi m
    have hk' := hi m'
    rw [← hmm] at hk'
    have := sign_rigid_h p hp u (v (i m)) _ _ hu (hrange m) (hrange m') hk hk'
    have h3 : (R.getD j []).getD m 0 = (R.getD j []).getD m' 0 := by exact_mod_cast this
    have hm : (m : ℕ) < (R.getD j []).length := by rw [hlen]; exact m.isLt
    have hm' : (m' : ℕ) < (R.getD j []).length := by rw [hlen]; exact m'.isLt
    rw [getD_eq_get _ _ _ hm, getD_eq_get _ _ _ hm'] at h3
    exact Fin.ext ((List.Nodup.getElem_inj_iff hndp).1 h3)
  have hbij : Function.Bijective i := Finite.injective_iff_bijective.mp hinj
  refine ⟨j, hj, u, Equiv.ofBijective i hbij,
    fun m => if (p : ℤ) ∣ v (i m) - u * (((R.getD j []).getD m 0 : ℕ) : ℤ) then 1 else -1, hu, ?_, ?_⟩
  · intro m
    by_cases h : (p : ℤ) ∣ v (i m) - u * (((R.getD j []).getD m 0 : ℕ) : ℤ)
    · left; exact if_pos h
    · right; exact if_neg h
  · intro m
    beta_reduce
    rw [Equiv.ofBijective_apply]
    by_cases h : (p : ℤ) ∣ v (i m) - u * (((R.getD j []).getD m 0 : ℕ) : ℤ)
    · rw [if_pos h, one_mul]; exact h
    · rw [if_neg h]
      have h2 := (hi m).resolve_left h
      have e : (-1 : ℤ) * v (i m) - u * (((R.getD j []).getD m 0 : ℕ) : ℤ) =
          -(v (i m) + u * (((R.getD j []).getD m 0 : ℕ) : ℤ)) := by ring
      rw [e]
      exact (dvd_neg).2 h2

end K7B
