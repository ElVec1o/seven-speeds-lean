import LRSpectrumFull.Sext6.K7B.ChkB
import Mathlib.Data.Nat.Notation
import Mathlib.Algebra.Ring.Nat
import Mathlib.Tactic.Ring

/-
# Sext7.WTab: table semantics and survivor enumeration for the mixed stage (core only)

Everything here is about the Bool definitions of `K7B.ChkB` (`wExp`, `wtOKs`, `wrow`, `survGo`, `surv`, `dig`, `cvec`).
* `wrow_testBit`, `wtab_sem` : the row `x, c` of a table whose range check `wtOKs p q WT 0 (n+1)` passed stores, at
  bit `k p + t`, exactly `decide (1 <= x) && wExp p q x c k t`  (for `x <= n`, `c, k < q`, `t < p`).
  The whole-table bound `wtBound` is NOT needed for this: `wrow` reads a window below `2^(q p)`.
* `wtOKs_append` : glue for table modules split into `x`-ranges.
* `accL`, `accL_testBit` : AND of the rows of a list (`K7B.acc6` is `accL` with `q = 6`).
* `codeL`, `survGo_complete`, `surv_complete`, `dig_codeL`, `cvec_getD`, `cvec_crt`, `codeL_zero` : the survivor
  enumeration `surv` contains every assignment with AND zero and nonzero code; digits of the code are the assignment.
-/
namespace LRSpectrumFull
namespace Sext7
open K7B

theorem wrow_testBit (WT RW q x c j : ℕ) :
    (wrow WT RW q x c).testBit j = (decide (j < RW) && WT.testBit ((x * q + c) * RW + j)) := by
  unfold wrow
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  simp [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem wtab_sem (p q n WT : ℕ) (hR : wtOKs p q WT 0 (n + 1) = true) (x c k t : ℕ)
    (hx : x ≤ n) (hc : c < q) (hk : k < q) (ht : t < p) :
    (wrow WT (q * p) q x c).testBit (k * p + t) = (decide (1 ≤ x) && wExp p q x c k t) := by
  rw [wrow_testBit]
  have hj : k * p + t < q * p := by
    have h1 := Nat.mul_le_mul_right p (show k + 1 ≤ q from hk)
    rw [add_mul, one_mul] at h1
    omega
  have h1 := (List.all_eq_true.1 hR) x (List.mem_range.2 (by omega))
  have h2 := (List.all_eq_true.1 h1) c (List.mem_range.2 hc)
  have h3 := (List.all_eq_true.1 h2) k (List.mem_range.2 hk)
  have h4 := (List.all_eq_true.1 h3) t (List.mem_range.2 ht)
  rw [zero_add] at h4
  rw [beq_iff_eq] at h4
  simp only [hj, decide_true, Bool.true_and]
  rw [← add_assoc]
  exact h4

theorem wtOKs_append (p q WT a b c : ℕ) (h1 : wtOKs p q WT a b = true) (h2 : wtOKs p q WT b c = true)
    (hab : a ≤ b) (hbc : b ≤ c) : wtOKs p q WT a c = true := by
  unfold wtOKs at *
  rw [List.all_eq_true] at *
  intro i hi
  rw [List.mem_range] at hi
  by_cases hib : i < b - a
  · exact h1 i (List.mem_range.2 hib)
  · have := h2 (a + i - b) (List.mem_range.2 (by omega))
    have e : b + (a + i - b) = a + i := by omega
    rw [e] at this
    exact this

/-- AND of the rows of a list of `(x, c)` pairs, started from `init`. -/
def accL (WT RW q : ℕ) (xs cs : List ℕ) (init : ℕ) : ℕ :=
  (xs.zip cs).foldl (fun acc xc => acc &&& wrow WT RW q xc.1 xc.2) init

theorem acc6_eq_accL (WT6 RW6 : ℕ) (xs cs : List ℕ) :
    acc6 WT6 RW6 xs cs = accL WT6 RW6 6 xs cs ((1 <<< RW6) - 1) := rfl

theorem accL_cons (WT RW q x c : ℕ) (xs cs : List ℕ) (init : ℕ) :
    accL WT RW q (x :: xs) (c :: cs) init = accL WT RW q xs cs (init &&& wrow WT RW q x c) := rfl

theorem accL_testBit (WT RW q : ℕ) : ∀ (xs cs : List ℕ) (init j : ℕ),
    (accL WT RW q xs cs init).testBit j =
      (init.testBit j && (xs.zip cs).all (fun xc => (wrow WT RW q xc.1 xc.2).testBit j)) := by
  intro xs
  induction xs with
  | nil => intro cs init j; cases cs <;> simp [accL]
  | cons x xs ih =>
    intro cs init j
    cases cs with
    | nil => simp [accL]
    | cons c cs =>
      rw [accL_cons, ih, List.zip_cons_cons, List.all_cons, Nat.testBit_and, Bool.and_assoc]

/-- the code of an assignment `cs` (first entry has weight 1). -/
def codeL (q : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: cs => c + q * codeL q cs

theorem foldl_mono (f : List ℕ → ℕ → List ℕ) (hmono : ∀ o cv, ∀ y ∈ o, y ∈ f o cv) :
    ∀ (l : List ℕ) (o : List ℕ) (y : ℕ), y ∈ o → y ∈ l.foldl f o := by
  intro l
  induction l with
  | nil => intro o y h; exact h
  | cons d l ih => intro o y h; exact ih _ y (hmono o d y h)

theorem foldl_mem (f : List ℕ → ℕ → List ℕ) (hmono : ∀ o cv, ∀ y ∈ o, y ∈ f o cv) (a c : ℕ)
    (hmem : ∀ o, a ∈ f o c) :
    ∀ (l : List ℕ), c ∈ l → ∀ o, a ∈ l.foldl f o := by
  intro l
  induction l with
  | nil => intro h; cases h
  | cons d l ih =>
    intro hc o
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hc with h | h
    · subst h; exact foldl_mono f hmono l _ a (hmem o)
    · exact ih h _

theorem survGo_mono (WT RW q : ℕ) : ∀ (xs : List ℕ) (acc code wgt : ℕ) (o : List ℕ) (y : ℕ),
    y ∈ o → y ∈ survGo WT RW q xs acc code wgt o := by
  intro xs
  induction xs with
  | nil =>
    intro acc code wgt o y h
    simp only [survGo]
    split_ifs
    · exact List.mem_cons_of_mem _ h
    · exact h
  | cons x xs ih =>
    intro acc code wgt o y h
    simp only [survGo]
    exact foldl_mono _ (fun o cv y hy => ih _ _ _ o y hy) _ o y h

theorem survGo_complete (WT RW q : ℕ) : ∀ (xs cs : List ℕ) (acc code wgt : ℕ) (out : List ℕ),
    xs.length = cs.length → (∀ c ∈ cs, c < q) → accL WT RW q xs cs acc = 0 →
    code + wgt * codeL q cs ≠ 0 →
    (code + wgt * codeL q cs) ∈ survGo WT RW q xs acc code wgt out := by
  intro xs
  induction xs with
  | nil =>
    intro cs acc code wgt out hlen hc hacc hnz
    cases cs with
    | nil =>
      simp only [accL, List.zip_nil_left, List.foldl_nil] at hacc
      simp only [codeL, mul_zero, add_zero] at hnz ⊢
      simp only [survGo, hacc, beq_self_eq_true, Bool.true_and]
      have : (code != 0) = true := by simpa using hnz
      rw [this]
      simp
    | cons c cs => simp at hlen
  | cons x xs ih =>
    intro cs acc code wgt out hlen hc hacc hnz
    cases cs with
    | nil => simp at hlen
    | cons c cs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hcq : c < q := hc c (List.mem_cons_self ..)
      have hc' : ∀ c' ∈ cs, c' < q := fun c' h => hc c' (List.mem_cons_of_mem _ h)
      have hacc' : accL WT RW q xs cs (acc &&& wrow WT RW q x c) = 0 := hacc
      have e : code + wgt * codeL q (c :: cs) = (code + c * wgt) + (wgt * q) * codeL q cs := by
        simp only [codeL]; ring
      rw [e] at hnz ⊢
      simp only [survGo]
      refine foldl_mem _ (fun o cv y hy => survGo_mono WT RW q xs _ _ _ o y hy) _ c ?_
        (List.range q) (List.mem_range.2 hcq) out
      intro o
      exact ih cs _ _ _ o hlen hc' hacc' hnz

theorem surv_complete (WT RW q : ℕ) (xs cs : List ℕ) (hlen : xs.length = cs.length)
    (hc : ∀ c ∈ cs, c < q) (hacc : accL WT RW q xs cs ((1 <<< RW) - 1) = 0)
    (hnz : codeL q cs ≠ 0) : codeL q cs ∈ surv WT RW q xs := by
  have := survGo_complete WT RW q xs cs ((1 <<< RW) - 1) 0 1 [] hlen hc hacc (by simpa using hnz)
  simpa [surv] using this

theorem codeL_zero (q : ℕ) (hq : 0 < q) : ∀ cs : List ℕ, codeL q cs = 0 → ∀ c ∈ cs, c = 0 := by
  intro cs
  induction cs with
  | nil => intro _ c h; cases h
  | cons c cs ih =>
    intro h c' hc'
    simp only [codeL] at h
    have h1 : c = 0 := by omega
    have h2 : codeL q cs = 0 := by
      have : q * codeL q cs = 0 := by omega
      rcases Nat.mul_eq_zero.1 this with h | h
      · omega
      · exact h
    rcases List.mem_cons.1 hc' with h | h
    · rw [h, h1]
    · exact ih h2 c' h

theorem dig_codeL (q : ℕ) : ∀ (cs : List ℕ) (i : ℕ), (∀ c ∈ cs, c < q) → i < cs.length →
    dig q (codeL q cs) i = cs.getD i 0 := by
  intro cs
  induction cs with
  | nil => intro i _ h; simp at h
  | cons c cs ih =>
    intro i hc hi
    have hcq : c < q := hc c (List.mem_cons_self ..)
    have hq : 0 < q := by omega
    have hc' : ∀ c' ∈ cs, c' < q := fun c' h => hc c' (List.mem_cons_of_mem _ h)
    cases i with
    | zero =>
      simp only [dig, codeL, pow_zero, Nat.div_one, List.getD_cons_zero]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcq]
    | succ i =>
      simp only [List.length_cons] at hi
      simp only [List.getD_cons_succ]
      rw [← ih i hc' (by omega)]
      simp only [dig, codeL]
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hcq, zero_add]

theorem cvec_getD (a b i : ℕ) (hi : i < 7) :
    (cvec a b).getD i 0 = (3 * dig 2 a i + 4 * dig 3 b i) % 6 := by
  simp [cvec, List.getD_eq_getElem?_getD, hi]

theorem cvec_crt (a b i : ℕ) (hi : i < 7) :
    (cvec a b).getD i 0 % 2 = dig 2 a i % 2 ∧ (cvec a b).getD i 0 % 3 = dig 3 b i % 3 := by
  rw [cvec_getD a b i hi]
  simp only [dig]
  generalize a / 2 ^ i = A
  generalize b / 3 ^ i = B
  omega

end Sext7
end LRSpectrumFull
