import LRSpectrumFull.Sext6.K313.Sound0
import LRSpectrumFull.Sext6.K7B.ChkB
/-
# K7B.SoundG: soundness of the generic DFS checker `stepG / dfsG / topG` (core only, no Mathlib)

Adapted from `K313/Sound0.lean` (layers L-b and L-c) to the seven-speed checker `K7B.ChkB`.
No Mathlib import: only `K313.Sound0` (itself core-only) and `K7B.ChkB`.

What is proved (all unconditional):
* `cv8` : coverage relation at threshold 1/8, STRICT form `8 * dist < p` (for odd `p` the strict and
  the non-strict form agree, see `K7B.SoundP.cover8_strict`), on residues `1..h`.
* `Env8`, `env8_of_tabOK` : the Bool table check `tabOK8` yields the mask rows semantics.
* `ClassIn7`, `Good7` : semantic leaf (some certified dilate `u * R[j]` lies in `s ∪ L`) and the search invariant.
* `leafB7_sound` : the certificate lookup `leafB7` implies `ClassIn7` for every `L`.
* `leavesG_sound`, `kids_sound7`, `stepG_sound`, `dfsG_sound`, `topG_sound`, `memB_rec7` : the generic skeleton
  is sound for ANY leaf test `leaf` that satisfies `hleaf : ∀ s, leaf s = true → ∀ L, ClassIn7 p R s L`.
Nothing about the generated data of any prime is used here.
-/
namespace K7B
open KC

/-- coverage relation on residues `1..h`, threshold 1/8, strict. -/
def cv8 (p h r a : Nat) : Prop :=
  1 ≤ r ∧ r ≤ h ∧ 1 ≤ a ∧ a ≤ h ∧ 8 * min ((r * a) % p) (p - (r * a) % p) < p

theorem cv8_comm (p h r a : Nat) : cv8 p h r a ↔ cv8 p h a r := by
  unfold cv8; rw [Nat.mul_comm r a]
  constructor <;> rintro ⟨a1, a2, a3, a4, a5⟩ <;> exact ⟨a3, a4, a1, a2, a5⟩

theorem cvb8_iff (p h r a : Nat) : cvb8 p h r a = true ↔ cv8 p h r a := by
  simp [cvb8, cv8, and_assoc]

structure Env8 (p h T M W : Nat) : Prop where
  hh : h < 256
  hHW : h < W
  rows : ∀ r, r < 256 → ∀ a, (msk T M W r).testBit a = true ↔ cv8 p h r a

theorem env8_of_tabOK (p h T M W : Nat) (h1 : h < 256) (h2 : h < W) (hM : M = 2 ^ W)
    (hT : tabOK8 p h T M W = true) : Env8 p h T M W := by
  refine ⟨h1, h2, ?_⟩
  intro r hr a
  by_cases ha : a < W
  · have := List.all_eq_true.1 hT r (List.mem_range.2 hr)
    have := List.all_eq_true.1 this a (List.mem_range.2 ha)
    rw [← cvb8_iff]
    simpa using this
  · have hlt : msk T M W r < 2 ^ W := by unfold msk; rw [hM]; exact Nat.mod_lt _ (Nat.two_pow_pos W)
    have : (msk T M W r).testBit a = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [this]
    constructor
    · intro h; cases h
    · intro hc; exact absurd (Nat.lt_of_le_of_lt hc.2.2.2.1 h2) ha

/-- semantic leaf: some certified dilate `u * R[j]` lies in `s ∪ L` (as residues `red p (u * x)`). -/
def ClassIn7 (p : Nat) (R : List (List Nat)) (s : Nat) (L : List Nat) : Prop :=
  ∃ j u, j < R.length ∧ 0 < u % p ∧ ∀ x ∈ R.getD j [],
    s.testBit (red p (u * x)) = true ∨ red p (u * x) ∈ L

theorem ClassIn7.mono {p : Nat} {R : List (List Nat)} {s : Nat} {L L' : List Nat}
    (hL : ∀ x, x ∈ L → x ∈ L') (c : ClassIn7 p R s L) : ClassIn7 p R s L' := by
  obtain ⟨j, u, h1, h2, h3⟩ := c
  exact ⟨j, u, h1, h2, fun x hx => (h3 x hx).imp id (hL _)⟩

theorem ClassIn7.shift {p : Nat} {R : List (List Nat)} {s c : Nat} {L L' : List Nat}
    (hc : c ∈ L) (hL : ∀ x, x ∈ L' → x ∈ L)
    (C : ClassIn7 p R (s ||| (1 <<< c)) L') : ClassIn7 p R s L := by
  obtain ⟨j, u, h1, h2, h3⟩ := C
  refine ⟨j, u, h1, h2, fun x hx => ?_⟩
  rcases h3 x hx with hh | hh
  · rw [Nat.testBit_or, bit_tb] at hh
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hh
    rcases hh with hh | hh
    · exact Or.inl hh
    · exact Or.inr (hh ▸ hc)
  · exact Or.inr (hL _ hh)

/-- search invariant: every cover `L` (at most `k` new picks, none in `ex`) of the uncovered set `unc`
    by `cv8` completes `s` to a `ClassIn7`. -/
def Good7 (p h : Nat) (R : List (List Nat)) (k s unc ex : Nat) : Prop :=
  ∀ L : List Nat, L.length ≤ k → (∀ t ∈ L, ex.testBit t = false) →
    (∀ a, unc.testBit a = true → ∃ t ∈ L, cv8 p h t a) → ClassIn7 p R s L

/-! ### leaf soundness -/

theorem dilMask_mono (p u : Nat) : ∀ (xs : List Nat) (m i : Nat), m.testBit i = true →
    (xs.foldl (fun m x => m ||| (1 <<< red p (u * x))) m).testBit i = true := by
  intro xs
  induction xs with
  | nil => intro m i h; simpa using h
  | cons x xs ih =>
    intro m i h
    simp only [List.foldl_cons]
    apply ih
    simp [Nat.testBit_or, h]

theorem dilMask_mem (p u : Nat) : ∀ (xs : List Nat) (m x : Nat), x ∈ xs →
    (xs.foldl (fun m x => m ||| (1 <<< red p (u * x))) m).testBit (red p (u * x)) = true := by
  intro xs
  induction xs with
  | nil => intro m x hx; simp at hx
  | cons y ys ih =>
    intro m x hx
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hx with h | h
    · subst h
      apply dilMask_mono
      simp [Nat.testBit_or]
    · exact ih _ x h

theorem leafB7_sound (p : Nat) (R : List (List Nat)) (D : List (Nat × Nat × Nat)) (s : Nat)
    (H : leafB7 p R D s = true) : ∀ L : List Nat, ClassIn7 p R s L := by
  intro L
  unfold leafB7 at H
  rw [List.any_eq_true] at H
  obtain ⟨e, _, h⟩ := H
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨_, h2⟩, h3⟩, h4⟩ := h
  refine ⟨e.2.1, e.2.2, h2, h3, fun x hx => Or.inl ?_⟩
  subst h4
  unfold dilMask
  exact dilMask_mem p e.2.2 _ 0 x hx

theorem leavesG_sound (leaf : Nat → Bool) (s : Nat) : ∀ f cand, leavesG leaf s f cand = true →
    ∀ i, cand.testBit i = true → leaf (s ||| (1 <<< i)) = true := by
  intro f
  induction f with
  | zero => intro cand h; simp [leavesG] at h; subst h; simp
  | succ f ih =>
    intro cand h i hi
    by_cases h0 : cand = 0
    · subst h0; simp at hi
    · obtain ⟨c, hb, hc, hy⟩ := lowb_spec cand h0
      simp only [leavesG, Bool.or_eq_true, beq_iff_eq, h0, false_or, Bool.and_eq_true] at h
      by_cases hic : i = c
      · subst hic; rw [← hb]; exact h.1
      · apply ih (clr cand) h.2 i
        rw [hy]; simp [hi, hic]

variable {p h T M W : Nat} {R : List (List Nat)}

theorem kids_sound7 (hE : Env8 p h T M W) (unc s k : Nat) (child : Nat → Nat → Nat → Bool)
    (hchild : ∀ u e s', BU u → BU s' → child u e s' = true → Good7 p h R k s' u e)
    (hu : BU unc) (hs : BU s) :
    ∀ f cand ex, (∀ i, cand.testBit i = true → i < 256) → kidsB child T M W unc s f cand ex = true →
    ∀ L : List Nat, L.length ≤ k + 1 → (∀ t ∈ L, ex.testBit t = false) →
    (∀ a, unc.testBit a = true → ∃ t ∈ L, cv8 p h t a) → (∃ t ∈ L, cand.testBit t = true) →
    ClassIn7 p R s L := by
  intro f
  induction f with
  | zero =>
    intro cand ex _ hk L _ _ _ ⟨t, _, ht⟩
    simp [kidsB] at hk; subst hk; simp at ht
  | succ f ih =>
    intro cand ex hcb hk L hlen hex hcov ⟨t, htL, htc⟩
    have h0 : cand ≠ 0 := by intro e; subst e; simp at htc
    obtain ⟨c, hb, hc, hy⟩ := lowb_spec cand h0
    have hc256 := hcb c hc
    have hidx : idx (1 <<< c) = c := idx_bit c hc256
    simp only [kidsB, Bool.or_eq_true, beq_iff_eq, h0, false_or, Bool.and_eq_true, hb, hidx] at hk
    obtain ⟨hk1, hk2⟩ := hk
    by_cases hcL : c ∈ L
    · have hbs : BU (s ||| 1 <<< c) := by
        intro i hi; rw [Nat.testBit_or, bit_tb] at hi
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hi
        rcases hi with hi | hi
        · exact hs i hi
        · subst hi; exact hc256
      have hgood := hchild _ _ _ (BU_diff hu) hbs hk1
      have hC := hgood (L.erase c) (by have := List.length_erase_of_mem hcL; omega)
        (fun t' ht' => hex t' (List.mem_of_mem_erase ht'))
        (by
          intro a ha
          rw [testBit_diff] at ha
          have ha1 : unc.testBit a = true := by cases hh : unc.testBit a <;> simp_all
          have ha2 : (msk T M W c).testBit a = false := by cases hh : (msk T M W c).testBit a <;> simp_all
          obtain ⟨t', ht'L, ht'cv⟩ := hcov a ha1
          refine ⟨t', (List.mem_erase_of_ne ?_).2 ht'L, ht'cv⟩
          intro e; subst e
          have := (hE.rows t' hc256 a).2 ht'cv
          rw [this] at ha2; cases ha2)
      exact ClassIn7.shift hcL (fun x hx => List.mem_of_mem_erase hx) hC
    · have htc' : t ≠ c := fun e => hcL (e ▸ htL)
      refine ih (clr cand) (ex ||| 1 <<< c) ?_ hk2 L hlen ?_ hcov ⟨t, htL, ?_⟩
      · intro i hi; rw [hy] at hi
        exact hcb i (by cases hh : cand.testBit i <;> simp_all)
      · intro t' ht'
        have : t' ≠ c := fun e => hcL (e ▸ ht')
        rw [Nat.testBit_or, bit_tb, hex t' ht']; simp [this, Ne.symm this]
      · rw [hy]; simp [htc, htc']

theorem stepG_sound (hE : Env8 p h T M W) (leaf : Nat → Bool)
    (hleaf : ∀ s, leaf s = true → ∀ L, ClassIn7 p R s L)
    (k : Nat) (rec : Nat → Nat → Nat → Bool)
    (hrec : ∀ u e s', BU u → BU s' → rec u e s' = true → Good7 p h R k s' u e)
    (unc ex s : Nat) (hu : BU unc) (hs : BU s)
    (hk : stepG leaf T M W k rec unc ex s = true) : Good7 p h R (k + 1) s unc ex := by
  intro L hlen hex hcov
  by_cases h0 : unc = 0
  · subst h0
    simp only [stepG, beq_self_eq_true, if_true] at hk
    exact hleaf s hk L
  · simp only [stepG, if_neg (by simpa using h0 : ¬ (unc == 0) = true)] at hk
    obtain ⟨c0, hb0, hc0, hy0⟩ := lowb_spec unc h0
    have hc0256 := hu c0 hc0
    have hidx : idx (1 <<< c0) = c0 := idx_bit c0 hc0256
    obtain ⟨t, htL, htcv⟩ := hcov c0 hc0
    have htrow : (msk T M W c0).testBit t = true := (hE.rows c0 hc0256 t).2 ((cv8_comm _ _ _ _).1 htcv)
    by_cases hlast : (k == 0) = true
    · simp only [hlast, if_true] at hk
      have hk0 : k = 0 := by simpa using hlast
      subst hk0
      have hLt : L = [t] := by
        match L, hlen, htL with
        | [], _, htL => simp at htL
        | [x], _, htL => simp at htL; rw [htL]
        | _ :: _ :: _, hl, _ => simp at hl
      subst hLt
      simp only [lastG, hb0, hidx] at hk
      have hacc : (andAll T M W 128 (clr unc) (msk T M W c0 ^^^ (msk T M W c0 &&& ex))).testBit t = true := by
        apply andAll_mono
        · rw [testBit_diff, htrow, hex t (by simp)]; rfl
        · intro a ha
          rw [hy0] at ha
          have ha1 : unc.testBit a = true := by cases hh : unc.testBit a <;> simp_all
          obtain ⟨t', ht', hcv'⟩ := hcov a ha1
          have : t' = t := by simpa using ht'
          subst this
          exact ⟨hu a ha1, (hE.rows a (hu a ha1) t').2 ((cv8_comm _ _ _ _).1 hcv')⟩
      have hleaf' := leavesG_sound leaf s 128 _ hk t hacc
      exact ClassIn7.shift (by simp) (fun x hx => by simp at hx) (hleaf _ hleaf' [])
    · simp only [hlast, if_false, Bool.false_eq_true] at hk
      simp only [hb0, hidx] at hk
      refine kids_sound7 hE unc s k rec hrec hu hs 128 _ ex ?_ hk L hlen hex hcov ⟨t, htL, ?_⟩
      · intro i hi; rw [testBit_diff] at hi
        have : (msk T M W c0).testBit i = true := by cases hh : (msk T M W c0).testBit i <;> simp_all
        exact Nat.lt_of_le_of_lt ((hE.rows c0 hc0256 i).1 this).2.2.2.1 hE.hh
      · rw [testBit_diff, htrow, hex t htL]; rfl

theorem dfsG_sound (hE : Env8 p h T M W) (leaf : Nat → Bool)
    (hleaf : ∀ s, leaf s = true → ∀ L, ClassIn7 p R s L) : ∀ k unc ex s, BU unc →
    BU s → dfsG leaf T M W k unc ex s = true → Good7 p h R k s unc ex := by
  intro k
  induction k with
  | zero =>
    intro unc ex s hu hs hk L hlen _ hcov
    by_cases h0 : unc = 0
    · subst h0; simp only [dfsG, beq_self_eq_true, if_true] at hk; exact hleaf s hk L
    · obtain ⟨c, _, hc, _⟩ := lowb_spec unc h0
      have : L = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this
      obtain ⟨t, ht, _⟩ := hcov c hc
      simp at ht
  | succ k ih =>
    intro unc ex s hu hs hk
    refine stepG_sound hE leaf hleaf k (dfsG leaf T M W k) ?_ unc ex s hu hs hk
    intro u e s' hu' hs'' hk'
    exact ih u e s' hu' hs'' hk'

theorem topG_sound (hE : Env8 p h T M W) (leaf : Nat → Bool)
    (hleaf : ∀ s, leaf s = true → ∀ L, ClassIn7 p R s L) (m : Nat) (rec : Nat → Nat → Nat → Bool)
    (hrec : ∀ u e s', BU u → BU s' → rec u e s' = true → Good7 p h R m s' u e) :
    ∀ D unc ex s, BU unc → BU s → topG leaf T M W m rec D unc ex s = true →
      Good7 p h R (m + D) s unc ex := by
  intro D
  induction D with
  | zero => intro unc ex s hu hs hk; exact hrec unc ex s hu hs hk
  | succ D ih =>
    intro unc ex s hu hs hk
    exact stepG_sound hE leaf hleaf (m + D) (topG leaf T M W m rec D)
      (fun u e s' hu' hs' hk' => ih u e s' hu' hs' hk') unc ex s hu hs hk

theorem memB_rec7 (m : Nat) (L : List (Nat × Nat × Nat))
    (hL : ∀ x ∈ L, ∀ u e s', BU u → BU s' → x.1 = u → x.2.1 = e → x.2.2 = s' → Good7 p h R m s' u e) :
    ∀ u e s', BU u → BU s' → memB L u e s' = true → Good7 p h R m s' u e := by
  intro u e s' hu hs hk
  simp only [memB, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨x, hx, ⟨e1, e2⟩, e3⟩ := hk
  exact hL x hx u e s' hu hs e1 e2 e3

end K7B
