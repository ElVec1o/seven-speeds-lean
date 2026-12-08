import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import LRSpectrumFull.Sext6.Statement
import LRSpectrumFull.Sext6.K313.Sound
import LRSpectrumFull.Sext6.K7B.SoundG
/-
# K7B.SoundP: from the Bool checker to `CleanPrime7` (seven speeds, threshold 1/8)

Adapted from the Mathlib layer of `K313/Sound.lean`.  Imports `K313.Sound` only to reuse the
prime-field lemmas `KC.red_cast`, `KC.red_range`, `KC.dz`, `KC.dz_neg`, `KC.bdist_eq`.

What is proved (unconditional, no generated data):
* `Hit8 N S`  : `S` is a closed hitting set mod `N` at threshold 1/8 (`8 * bdist <= N`, non-strict).
* `CleanPrime7 p R` : every hitting set `S` mod `p` of at most 7 nonzero residues contains, up to sign, a
  unit multiple `u * R[j]` of one of the certified reps `R[j]`.
* `CoreStmt7`, `unc0_key8`, `core7_of_good` : the search invariant `Good7 .. 6 2 (unc0 ..) 2` gives the core statement
  on residues `1..h` containing residue 1.
* `cover8_strict` : for odd `p`, `8 b <= p` iff `8 b < p` (the strict table coincides with the non-strict hitting set).
* `clean7_of_core` : `CoreStmt7 p ((p-1)/2) R` gives `CleanPrime7 p R` for prime `p > 8`.
* `chk7_sound_split` : tables + sub-root DFS checks + top assembly give `CleanPrime7 p R`, for prime `8 < p < 512`.
In `chk7_sound_split` the split depth enters as `m + d = 6` (no truncated subtraction),
and `h, M, W` are parameters tied to `p` by `h = (p-1)/2`, `W = h+1`, `M = 2^W` (the usual statement is
the instance `chk7_sound_split_std`).
-/
namespace K7B
open KC LRSpectrumFull.Sext6

variable {p h T M W : Nat} {R : List (List Nat)}

/-- closed hitting set mod `N` at threshold 1/8: every nonzero class `a` has `r ∈ S` with `8 * bdist N (r a) ≤ N`. -/
def Hit8 (N : ℕ) (S : Finset ℤ) : Prop :=
  ∀ a : ℤ, ¬ (N : ℤ) ∣ a → ∃ r ∈ S, 8 * bdist N (r * a) ≤ N

/-- `p` is clean for seven speeds relative to the rep list `R`: every closed hitting set mod `p` of at most 7
nonzero residues contains, up to sign and a unit `u`, all entries of some rep `R[j]`. -/
def CleanPrime7 (p : ℕ) (R : List (List ℕ)) : Prop :=
  ∀ S : Finset ℤ, S.card ≤ 7 → (∀ r ∈ S, ¬ (p : ℤ) ∣ r) → Hit8 p S →
    ∃ j < R.length, ∃ u : ℤ, ¬ (p : ℤ) ∣ u ∧
      ∀ x ∈ R.getD j [], ∃ r ∈ S, (p : ℤ) ∣ r - u * (x : ℤ) ∨ (p : ℤ) ∣ r + u * (x : ℤ)

/-- what the search proves, as a statement about residue sets in `1..h` containing residue `1`. -/
def CoreStmt7 (p h : ℕ) (R : List (List ℕ)) : Prop :=
  ∀ Rs : Finset ℕ, Rs.card ≤ 7 → 1 ∈ Rs → (∀ r ∈ Rs, 1 ≤ r ∧ r ≤ h) →
    (∀ a, 1 ≤ a → a ≤ h → ∃ r ∈ Rs, cv8 p h r a) →
    ∃ j u, j < R.length ∧ 0 < u % p ∧ ∀ x ∈ R.getD j [], red p (u * x) ∈ Rs

theorem unc0_key8 (hE : Env8 p h T M W) (hM : M = 2 ^ W) (hW : W = h + 1) :
    ∀ a, (unc0 T M W).testBit a = true → 1 ≤ a ∧ a ≤ h ∧ ¬ cv8 p h 1 a := by
  have hMW : ∀ a, (M - 1).testBit a = decide (a < W) := fun a => by
    rw [hM]; exact Nat.testBit_two_pow_sub_one W a
  have h1' : ∀ a : Nat, (1 : Nat).testBit a = decide (a = 0) := by
    intro a; cases a <;> simp [Nat.testBit_succ]
  have key : ∀ a, (unc0 T M W).testBit a = true → 1 ≤ a ∧ a ≤ h ∧ ¬ cv8 p h 1 a := by
    intro a hu
    have hrow := hE.rows 1 (by norm_num) a
    simp only [unc0, Nat.testBit_xor, hMW, h1'] at hu
    by_cases hr : (msk T M W 1).testBit a = true
    · have hc := hrow.1 hr
      have ha1 : 1 ≤ a := hc.2.2.1
      have ha2 : a ≤ h := hc.2.2.2.1
      have : a < W := by omega
      rw [hr] at hu
      simp [this, show a ≠ 0 by omega] at hu
    · have hr' : (msk T M W 1).testBit a = false := by simpa using hr
      rw [hr'] at hu
      have hnc : ¬ cv8 p h 1 a := fun hc => hr (hrow.2 hc)
      by_cases ha0 : a = 0
      · subst ha0
        have hW0 : 0 < W := by omega
        simp [hW0] at hu
      · by_cases haW : a < W
        · exact ⟨by omega, by omega, hnc⟩
        · simp [haW, ha0] at hu
  exact key

theorem core7_of_good (hE : Env8 p h T M W) (hM : M = 2 ^ W) (hW : W = h + 1)
    (hg : Good7 p h R 6 2 (unc0 T M W) 2) : CoreStmt7 p h R := by
  intro Rs hcard h1 hR hit
  have key := unc0_key8 hE hM hW
  have hex : ∀ t ∈ (Rs.erase 1).toList, (2 : Nat).testBit t = false := by
    intro t ht
    rw [Finset.mem_toList, Finset.mem_erase] at ht
    have h2 : (2 : Nat).testBit t = decide (1 = t) := by
      simpa using Nat.testBit_two_pow (n := 1) (m := t)
    rw [h2]; simp [Ne.symm ht.1]
  have hcov : ∀ a, (unc0 T M W).testBit a = true → ∃ t ∈ (Rs.erase 1).toList, cv8 p h t a := by
    intro a ha
    obtain ⟨ha1, ha2, hnc⟩ := key a ha
    obtain ⟨r, hrR, hrc⟩ := hit a ha1 ha2
    have hr1 : r ≠ 1 := by
      intro e; subst e
      exact hnc hrc
    refine ⟨r, by rw [Finset.mem_toList, Finset.mem_erase]; exact ⟨hr1, hrR⟩, ?_⟩
    exact hrc
  have hlen : (Rs.erase 1).toList.length ≤ 6 := by
    rw [Finset.length_toList, Finset.card_erase_of_mem h1]; omega
  obtain ⟨j, u, hj, hu0, hu3⟩ := hg _ hlen hex hcov
  refine ⟨j, u, hj, hu0, fun x hx => ?_⟩
  rcases hu3 x hx with hh | hh
  · have h2 : (2 : Nat).testBit (red p (u * x)) = decide (1 = red p (u * x)) := by
      simpa using Nat.testBit_two_pow (n := 1) (m := red p (u * x))
    rw [h2] at hh
    have : 1 = red p (u * x) := by simpa using hh
    rw [← this]; exact h1
  · exact Finset.mem_of_mem_erase (Finset.mem_toList.1 hh)

/-- for odd `p`: `8 b ≤ p ↔ 8 b < p` (equality `8 b = p` would make `p` even). -/
theorem cover8_strict (p b : ℕ) (hp2 : p % 2 = 1) : 8 * b ≤ p ↔ 8 * b < p := by omega

theorem cover8_iff (p : ℕ) [Fact p.Prime] (r a : ℕ) :
    8 * min ((r * a) % p) (p - (r * a) % p) < p ↔ 8 * KC.dz p ((r * a : ℕ) : ZMod p) < p := by
  unfold KC.dz
  rw [ZMod.val_natCast]

theorem clean7_of_core (p : ℕ) (hp : p.Prime) (hp8 : 8 < p) (R : List (List ℕ))
    (hC : CoreStmt7 p ((p - 1) / 2) R) : CleanPrime7 p R := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact (1 < p) := ⟨by omega⟩
  have hp2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  intro S hcard hnz hit
  have hne : ∀ z : ℤ, ¬ (p : ℤ) ∣ z → (z : ZMod p) ≠ 0 := fun z hz h0 =>
    hz ((ZMod.intCast_zmod_eq_zero_iff_dvd z p).1 h0)
  obtain ⟨r0, hr0S, -⟩ := hit 1 (by
    intro h; have := Int.le_of_dvd one_pos h; omega)
  set x0 : ZMod p := (r0 : ZMod p) with hx0
  have hx0ne : x0 ≠ 0 := hne r0 (hnz r0 hr0S)
  have hunit : IsUnit x0 := (isUnit_iff_ne_zero (G₀ := ZMod p)).2 hx0ne
  have hinv : x0⁻¹ * x0 = 1 := ZMod.inv_mul_of_unit x0 hunit
  have hinv2 : x0 * x0⁻¹ = 1 := by rw [mul_comm]; exact hinv
  have hinv0 : x0⁻¹ ≠ 0 := fun h0 => by rw [h0, zero_mul] at hinv; exact zero_ne_one hinv
  let φ : ℤ → ℕ := fun r => red p ((x0⁻¹ * (r : ZMod p)).val)
  have hφcast : ∀ r : ℤ, ((φ r : ℕ) : ZMod p) = x0⁻¹ * (r : ZMod p) ∨
      ((φ r : ℕ) : ZMod p) = -(x0⁻¹ * (r : ZMod p)) := by
    intro r
    have := red_cast p ((x0⁻¹ * (r : ZMod p)).val)
    rwa [ZMod.natCast_zmod_val] at this
  have hφne : ∀ r ∈ S, (x0⁻¹ * (r : ZMod p)) ≠ 0 := fun r hr =>
    mul_ne_zero hinv0 (hne r (hnz r hr))
  have hφrange : ∀ r ∈ S, 1 ≤ φ r ∧ φ r ≤ (p - 1) / 2 := by
    intro r hr
    have hv : (x0⁻¹ * (r : ZMod p)).val ≠ 0 := fun h0 => hφne r hr ((ZMod.val_eq_zero _).1 h0)
    have hlt := ZMod.val_lt (x0⁻¹ * (r : ZMod p))
    refine red_range p hp2 _ ?_
    rw [Nat.mod_eq_of_lt hlt]; exact hv
  have hcore := hC (S.image φ) (Finset.card_image_le.trans hcard)
    (by
      rw [Finset.mem_image]
      refine ⟨r0, hr0S, ?_⟩
      show red p ((x0⁻¹ * (r0 : ZMod p)).val) = 1
      rw [← hx0, hinv, ZMod.val_one]
      unfold red; simp only []
      rw [Nat.mod_eq_of_lt (by omega)]; split_ifs <;> omega)
    (by
      intro r hr; rw [Finset.mem_image] at hr
      obtain ⟨s, hs, rfl⟩ := hr; exact hφrange s hs)
    (by
      intro a ha1 ha2
      have hpa : ¬ (p : ℤ) ∣ ((x0⁻¹.val : ℤ) * (a : ℤ)) := by
        intro hd
        have h0 : (((x0⁻¹.val : ℤ) * (a : ℤ) : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hd
        push_cast at h0
        rw [ZMod.natCast_zmod_val] at h0
        have hane : (a : ZMod p) ≠ 0 := by
          intro h0'
          have := (ZMod.natCast_eq_zero_iff a p).1 h0'
          have := Nat.le_of_dvd (by omega) this
          omega
        exact mul_ne_zero hinv0 hane h0
      obtain ⟨r, hrS, hrh⟩ := hit _ hpa
      refine ⟨φ r, Finset.mem_image_of_mem _ hrS, ?_⟩
      obtain ⟨hφ1, hφ2⟩ := hφrange r hrS
      refine ⟨hφ1, hφ2, ha1, ha2, ?_⟩
      rw [cover8_iff]
      rw [bdist_eq] at hrh
      have e1 : (((r * ((x0⁻¹.val : ℤ) * (a : ℤ)) : ℤ)) : ZMod p) = x0⁻¹ * (r : ZMod p) * (a : ZMod p) := by
        push_cast; rw [ZMod.natCast_zmod_val]; ring
      rw [e1] at hrh
      have hrh' : 8 * dz p (x0⁻¹ * (r : ZMod p) * (a : ZMod p)) ≤ p := by exact_mod_cast hrh
      have hrh'' : 8 * dz p (x0⁻¹ * (r : ZMod p) * (a : ZMod p)) < p := by omega
      push_cast
      rcases hφcast r with hc | hc
      · rw [hc]; simpa [mul_assoc, mul_comm, mul_left_comm] using hrh''
      · rw [hc, neg_mul, dz_neg]; simpa [mul_assoc, mul_comm, mul_left_comm] using hrh'')
  obtain ⟨j, u, hj, hu0', hu3⟩ := hcore
  have hu0 : (u : ZMod p) ≠ 0 := by
    intro h0
    have h1 := (ZMod.natCast_eq_zero_iff u p).1 h0
    have h2 : u % p = 0 := Nat.mod_eq_zero_of_dvd h1
    omega
  refine ⟨j, hj, r0 * u, ?_, ?_⟩
  · intro hd
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hd
    push_cast at h0
    exact mul_ne_zero hx0ne hu0 h0
  · intro x hx
    obtain ⟨hs, hsS, hsφ⟩ := Finset.mem_image.1 (hu3 x hx)
    refine ⟨hs, hsS, ?_⟩
    have hc1 := hφcast hs
    have hc2 := red_cast p (u * x)
    rw [hsφ] at hc1
    push_cast at hc2
    have hr : (hs : ZMod p) = x0 * (x0⁻¹ * (hs : ZMod p)) := by
      rw [← mul_assoc, hinv2, one_mul]
    have hdv : ∀ z : ℤ, (z : ZMod p) = 0 → (p : ℤ) ∣ z := fun z hz =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd z p).1 hz
    rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2
    · left; apply hdv; push_cast; rw [hr, ← h1, h2]; simp [hx0]; ring
    · right; apply hdv; push_cast
      have : x0⁻¹ * (hs : ZMod p) = -((u : ZMod p) * x) := by rw [← h1]; exact h2
      rw [hr, this]; simp [hx0]; ring
    · right; apply hdv; push_cast
      have : x0⁻¹ * (hs : ZMod p) = -((u : ZMod p) * x) := by
        have := h1.symm.trans h2; exact neg_inj.1 (by rw [← this]; ring_nf)
      rw [hr, this]; simp [hx0]; ring
    · left; apply hdv; push_cast
      have : x0⁻¹ * (hs : ZMod p) = ((u : ZMod p) * x) := by
        have := h1.symm.trans h2; exact neg_inj.1 this
      rw [hr, this]; simp [hx0]; ring

theorem bu2 : BU 2 := by
  intro a ha
  have h2 : (2 : Nat).testBit a = decide (1 = a) := by simpa using Nat.testBit_two_pow (n := 1) (m := a)
  rw [h2] at ha; simp at ha; omega

theorem good_root_of_top7 (hE : Env8 p h T M W) (hM : M = 2 ^ W) (hW : W = h + 1)
    (leaf : Nat → Bool) (hleaf : ∀ s, leaf s = true → ∀ L, ClassIn7 p R s L)
    (m d : Nat) (hmd : m + d = 6) (L : List (Nat × Nat × Nat))
    (hL : ∀ x ∈ L, dfsG leaf T M W m x.1 x.2.1 x.2.2 = true)
    (htop : topG leaf T M W m (memB L) d (unc0 T M W) 2 2 = true) :
    Good7 p h R 6 2 (unc0 T M W) 2 := by
  have key := unc0_key8 hE hM hW
  have hBU : BU (unc0 T M W) := by
    intro a ha; have := key a ha; have := hE.hh; omega
  have hmain := topG_sound hE leaf hleaf m (memB L) ?_ d (unc0 T M W) 2 2 hBU bu2 htop
  · rw [hmd] at hmain; exact hmain
  · intro u e s' hu hs hk
    simp only [memB, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨x, hx, ⟨e1, e2⟩, e3⟩ := hk
    have := hL x hx
    rw [e1, e2, e3] at this
    exact dfsG_sound hE leaf hleaf m u e s' hu hs this

/-- SOUNDNESS (split form): table check + sub-root checks + top assembly give `CleanPrime7 p R`. -/
theorem chk7_sound_split (p h T M W : ℕ) (R : List (List ℕ)) (D : List (ℕ × ℕ × ℕ))
    (hp : p.Prime) (hp8 : 8 < p) (hp512 : p < 512)
    (hh : h = (p - 1) / 2) (hW : W = h + 1) (hM : M = 2 ^ W)
    (hT : tabOK8 p h T M W = true)
    (m d : ℕ) (hmd : m + d = 6) (L : List (ℕ × ℕ × ℕ))
    (hL : ∀ x ∈ L, dfsG (leafB7 p R D) T M W m x.1 x.2.1 x.2.2 = true)
    (htop : topG (leafB7 p R D) T M W m (memB L) d (unc0 T M W) 2 2 = true) :
    CleanPrime7 p R := by
  have hE := env8_of_tabOK p h T M W (by omega) (by omega) hM hT
  have hg := good_root_of_top7 hE hM hW (leafB7 p R D) (fun s hs => leafB7_sound p R D s hs) m d hmd L hL htop
  have hc := core7_of_good hE hM hW hg
  subst hh
  exact clean7_of_core p hp hp8 R hc

/-- the statement of the plan: `h = (p-1)/2`, `W = h+1`, `M = 2^W`, depth split `m + d = 6`. -/
theorem chk7_sound_split_std (p T : ℕ) (R : List (List ℕ)) (D : List (ℕ × ℕ × ℕ))
    (hp : p.Prime) (hp8 : 8 < p) (hp512 : p < 512)
    (hT : tabOK8 p ((p - 1) / 2) T (2 ^ ((p - 1) / 2 + 1)) ((p - 1) / 2 + 1) = true)
    (m d : ℕ) (hmd : m + d = 6) (L : List (ℕ × ℕ × ℕ))
    (hL : ∀ x ∈ L, dfsG (leafB7 p R D) T (2 ^ ((p - 1) / 2 + 1)) ((p - 1) / 2 + 1) m x.1 x.2.1 x.2.2 = true)
    (htop : topG (leafB7 p R D) T (2 ^ ((p - 1) / 2 + 1)) ((p - 1) / 2 + 1) m (memB L) d
      (unc0 T (2 ^ ((p - 1) / 2 + 1)) ((p - 1) / 2 + 1)) 2 2 = true) : CleanPrime7 p R :=
  chk7_sound_split p ((p - 1) / 2) T (2 ^ ((p - 1) / 2 + 1)) ((p - 1) / 2 + 1) R D hp hp8 hp512 rfl rfl rfl
    hT m d hmd L hL htop

end K7B

#print axioms K7B.leafB7_sound
#print axioms K7B.stepG_sound
#print axioms K7B.core7_of_good
#print axioms K7B.clean7_of_core
#print axioms K7B.chk7_sound_split
