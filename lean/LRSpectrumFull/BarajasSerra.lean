/-
The lonely runner bound for six speeds, following J. Barajas and O. Serra, "The lonely runner with seven
runners", Electron. J. Combin. 15 (2008), R48.  Section numbers in the `BarajasSerra*` files refer to that paper.
The proof is completed in the companion modules; some printed intermediate statements are proved in a repaired form.
-/

import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import LRSpectrumFull.NearestInteger
import LRSpectrumFull.MaxLoneliness

namespace LRSpectrumFull.BarajasSerra

open LRSpectrumFull

/-- `nu_p(x)`, the `p`-adic valuation of a positive natural number, eq. before Lemma 2.
We reuse Mathlib's `padicValNat`; this `def` exists only to fix notation matching the paper. -/
noncomputable def nu (p x : ℕ) : ℕ := padicValNat p x

/-- `r_p(x)`, the leading nonzero base-`p` digit of `x` (paper, Section 2, just before Lemma 2). -/
noncomputable def rp (p x : ℕ) : ℕ := (x / p ^ nu p x) % p

/-- `q(x)`, the index of the `(N/p)`-arc containing the residue of `x` mod `N = p^(m+1)`
(paper, Section 2, definition of `q = q_{p,m}`). -/
def qarc (p m N x : ℕ) : ℕ := ((x % N) / p ^ m) % p

/-- The `p`-level sets `D_p(i) = {d in D : nu_p(d) = i}` (paper, Section 2). -/
noncomputable def Dlevel (p : ℕ) (D : Finset ℕ) (i : ℕ) : Finset ℕ :=
  D.filter (fun d => nu p d = i)

/-- `Lambda_{j,p}` for `j < m`: the multiplier family `{1 + p^(m-j) k : 0 <= k < p}`
(paper, Section 2, just before eq. (2)). -/
def Lam (j m p : ℕ) : Finset ℕ :=
  (Finset.range p).image (fun k => 1 + p ^ (m - j) * k)

def LamTop (p : ℕ) : Finset ℕ := (Finset.range (p - 1)).image (fun k => k + 1)

theorem LamTop_card (p : ℕ) : (LamTop p).card = p - 1 := by
  unfold LamTop
  rw [Finset.card_image_of_injective _ (add_left_injective 1), Finset.card_range]

theorem mem_LamTop (p k : ℕ) : k ∈ LamTop p ↔ 1 ≤ k ∧ k ≤ p - 1 := by
  unfold LamTop
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩

/-- `qarc` is unchanged by adding a multiple of the modulus `N`. Trivial periodicity fact,
proved first since everything below reduces to it. -/
theorem qarc_periodic (p m N x c : ℕ) :
    qarc p m N (x + N * c) = qarc p m N x := by
  unfold qarc
  rw [Nat.add_mul_mod_self_left]

/-- Core digit-shift identity: adding `p^m * e` (`e < p`) to `x` shifts exactly the top
(`m`-th) base-`p` digit of `x mod p^(m+1)` by `e`, wrapping mod `p`, with no effect on lower
digits and no leakage above the top digit (since `N = p^(m+1)` has no room for a digit `m+1`).
This is the arithmetic engine behind eq. (3) of the paper. -/
theorem qarc_add_topmul (p m : ℕ) (hp : 0 < p) (x e : ℕ) (he : e < p) :
    qarc p m (p ^ (m + 1)) (x + p ^ m * e) = (qarc p m (p ^ (m + 1)) x + e) % p := by
  unfold qarc
  have hpm : 0 < p ^ m := pow_pos hp m
  have hNpm : p ^ (m + 1) = p ^ m * p := pow_succ p m
  set N := p ^ (m + 1) with hN
  have he' : p ^ m * e < N := by rw [hNpm]; exact (Nat.mul_lt_mul_left hpm).mpr he
  have hstep1 : (x + p ^ m * e) % N = (x % N + p ^ m * e) % N := by
    conv_lhs => rw [Nat.add_mod]
    rw [Nat.mod_eq_of_lt he']
  rw [hstep1]
  have hdr : x % N = p ^ m * (x % N / p ^ m) + x % N % p ^ m := (Nat.div_add_mod (x % N) (p ^ m)).symm
  set d := x % N / p ^ m with hd
  set r0 := x % N % p ^ m with hr0
  have hx0lt : x % N < N := Nat.mod_lt x (by positivity)
  have hr0lt : r0 < p ^ m := Nat.mod_lt _ hpm
  have hdlt : d < p := by
    rw [hd]
    rw [Nat.div_lt_iff_lt_mul hpm]
    rw [mul_comm]
    rw [← hNpm]
    exact hx0lt
  set A := (d + e) % p with hA
  set c := (d + e) / p with hc
  have hde : d + e = p * c + A := by rw [hc, hA]; exact (Nat.div_add_mod (d + e) p).symm
  have hAltp : A < p := Nat.mod_lt _ hp
  have key : x % N + p ^ m * e = (p ^ m * A + r0) + N * c := by
    have h1 : x % N + p ^ m * e = p ^ m * (d + e) + r0 := by
      conv_lhs => rw [hdr]
      ring
    rw [h1, hde]
    have h2 : p ^ m * (p * c + A) = p ^ m * A + p ^ m * p * c := by ring
    rw [h2, hNpm]; ring
  have hAlt : p ^ m * A + r0 < N := by
    have hA1 : A + 1 ≤ p := hAltp
    have h1 : p ^ m * A + p ^ m ≤ p ^ m * p := by
      have : p ^ m * (A + 1) ≤ p ^ m * p := Nat.mul_le_mul_left _ hA1
      calc p ^ m * A + p ^ m = p ^ m * (A + 1) := by ring
        _ ≤ p ^ m * p := this
    have h2 : p ^ m * A + r0 < p ^ m * A + p ^ m := by omega
    rw [hNpm]
    omega
  rw [key, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hAlt]
  have hdiv : (p ^ m * A + r0) / p ^ m = A := by
    rw [Nat.add_comm, Nat.add_mul_div_left r0 A hpm]
    simp [Nat.div_eq_of_lt hr0lt]
  rw [hdiv, Nat.mod_eq_of_lt hAltp, Nat.mod_eq_of_lt hdlt]

/-- **Carry lemma, general form.** Adding any two naturals `x, y`, the top (`m`-th) base-`p`
digit of the sum is the sum of the two top digits plus a carry-in from the lower digits, that
carry always being `0` or `1` (standard fact about base-`p` addition: at any digit position, the
carry-out of a digit-by-digit add is bounded by the number of summands minus one). This is the
atomic fact behind the paper's eq. (5) (`q((j+1)d) ⊂ q(jd) + q(d) + {0,1}`); the theorem below
specializes it to `x = j*d`, `y = d`. -/
theorem qarc_add_carry (p m : ℕ) (hp : 0 < p) (x y : ℕ) :
    ∃ c, c < 2 ∧
      qarc p m (p ^ (m + 1)) (x + y)
        = (qarc p m (p ^ (m + 1)) x + qarc p m (p ^ (m + 1)) y + c) % p := by
  set N := p ^ (m + 1) with hN
  have hpm : 0 < p ^ m := pow_pos hp m
  have hNpm : N = p ^ m * p := by rw [hN, pow_succ]
  have hNpos : 0 < N := by rw [hN]; positivity
  have hxymod : (x + y) % N = (x % N + y % N) % N := Nat.add_mod x y N
  set a := x % N with ha
  set b := y % N with hb
  have haltN : a < N := Nat.mod_lt _ hNpos
  have hbltN : b < N := Nat.mod_lt _ hNpos
  -- digit decompositions of a, b
  set qa := a / p ^ m with hqa
  set ra := a % p ^ m with hra
  set qb := b / p ^ m with hqb
  set rb := b % p ^ m with hrb
  have hadecomp : a = p ^ m * qa + ra := (Nat.div_add_mod a (p ^ m)).symm
  have hbdecomp : b = p ^ m * qb + rb := (Nat.div_add_mod b (p ^ m)).symm
  have hralt : ra < p ^ m := Nat.mod_lt _ hpm
  have hrblt : rb < p ^ m := Nat.mod_lt _ hpm
  have hqalt : qa < p := by
    have : qa < N / p ^ m := by
      rw [hqa]; exact Nat.div_lt_div_of_lt_of_dvd (Dvd.intro p hNpm.symm) haltN
    rwa [hNpm, Nat.mul_div_cancel_left p hpm] at this
  have hqblt : qb < p := by
    have : qb < N / p ^ m := by
      rw [hqb]; exact Nat.div_lt_div_of_lt_of_dvd (Dvd.intro p hNpm.symm) hbltN
    rwa [hNpm, Nat.mul_div_cancel_left p hpm] at this
  have hqaeq : qarc p m N x = qa := by
    unfold qarc; rw [← ha, ← hqa, Nat.mod_eq_of_lt hqalt]
  have hqbeq : qarc p m N y = qb := by
    unfold qarc; rw [← hb, ← hqb, Nat.mod_eq_of_lt hqblt]
  -- low-digit carry: ra + rb = p^m * carryLow + r', carryLow < 2
  set carryLow := (ra + rb) / p ^ m with hcl
  set r' := (ra + rb) % p ^ m with hr'
  have hlowsum : ra + rb = p ^ m * carryLow + r' := (Nat.div_add_mod (ra + rb) (p ^ m)).symm
  have hrltlt : r' < p ^ m := Nat.mod_lt _ hpm
  have hcllt : carryLow < 2 := by
    rw [hcl, Nat.div_lt_iff_lt_mul hpm]
    omega
  -- top-digit carry: qa + qb + carryLow = p * carryTop + digit, digit < p
  set S := qa + qb + carryLow with hS
  set digit := S % p with hdig
  set carryTop := S / p with hct
  have hSdecomp : S = p * carryTop + digit := (Nat.div_add_mod S p).symm
  have hdiglt : digit < p := Nat.mod_lt _ hp
  have habsum : a + b = N * carryTop + (p ^ m * digit + r') := by
    have h1 : a + b = p ^ m * S + r' := by
      rw [hadecomp, hbdecomp]; rw [show p ^ m * qa + ra + (p ^ m * qb + rb)
        = p ^ m * (qa + qb) + (ra + rb) by ring, hlowsum]
      rw [hS]; ring
    rw [h1, hSdecomp]
    have h2 : p ^ m * (p * carryTop + digit) = N * carryTop + p ^ m * digit := by
      rw [hNpm]; ring
    rw [h2]; ring
  have hrem_lt : p ^ m * digit + r' < N := by
    have h1 : p ^ m * digit + p ^ m ≤ p ^ m * p := by
      have : p ^ m * (digit + 1) ≤ p ^ m * p := Nat.mul_le_mul_left _ (by omega)
      calc p ^ m * digit + p ^ m = p ^ m * (digit + 1) := by ring
        _ ≤ p ^ m * p := this
    have h2 : p ^ m * digit + r' < p ^ m * digit + p ^ m := by omega
    rw [hNpm]; omega
  have habmod : (a + b) % N = p ^ m * digit + r' := by
    rw [habsum, Nat.add_comm (N * carryTop), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
  refine ⟨carryLow, hcllt, ?_⟩
  have hqxy : qarc p m N (x + y) = digit := by
    unfold qarc
    rw [hxymod, habmod]
    have hdivd : (p ^ m * digit + r') / p ^ m = digit := by
      rw [Nat.add_comm, Nat.add_mul_div_left r' digit hpm]
      simp [Nat.div_eq_of_lt hrltlt]
    rw [hdivd, Nat.mod_eq_of_lt hdiglt]
  rw [hqxy, hqaeq, hqbeq, hdig, hS]

/-- **Cumulative small-integer carry bound (paper's eq. (5), second inclusion).** For `j >= 1`,
multiplying `d` by the literal small integer `j` shifts `qarc d` by exactly `j` times itself, up
to a carry `c` bounded by `j - 1` (not just `0`/`1`, since carries accumulate across the `j - 1`
addition steps `d, 2d, ..., jd`). This is distinct from `qarc_mul_lam_eq`/`qarc_mul_lam_gt`, which
handle unit multipliers `1 + p^(m-r)*k`, not literal small `j`. -/
theorem qarc_mul_smallint_carry (p m : ℕ) (hp : 0 < p) (d j : ℕ) (hj : 1 ≤ j) :
    ∃ c, c ≤ j - 1 ∧
      qarc p m (p ^ (m + 1)) (j * d)
        = (j * qarc p m (p ^ (m + 1)) d + c) % p := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0
      have hqlt : qarc p m (p ^ (m + 1)) d < p := by unfold qarc; exact Nat.mod_lt _ hp
      exact ⟨0, by omega, by simp [Nat.mod_eq_of_lt hqlt]⟩
    · obtain ⟨c, hcle, heq⟩ := ih hj0
      obtain ⟨c2, hc2lt, heq2⟩ := qarc_add_carry p m hp (j * d) d
      have hjd1 : (j + 1) * d = j * d + d := by ring
      refine ⟨c + c2, by omega, ?_⟩
      rw [hjd1, heq2]
      have hmod1 : Nat.ModEq p (j * qarc p m (p ^ (m + 1)) d + c) (qarc p m (p ^ (m + 1)) (j * d)) := by
        unfold Nat.ModEq
        rw [Nat.mod_eq_of_lt (heq ▸ Nat.mod_lt _ hp : qarc p m (p ^ (m + 1)) (j * d) < p)]
        exact heq.symm
      have hmod2 : Nat.ModEq p
          (j * qarc p m (p ^ (m + 1)) d + c + qarc p m (p ^ (m + 1)) d + c2)
          (qarc p m (p ^ (m + 1)) (j * d) + qarc p m (p ^ (m + 1)) d + c2) :=
        (hmod1.add_right (qarc p m (p ^ (m + 1)) d)).add_right c2
      have hgoal : Nat.ModEq p
          ((j + 1) * qarc p m (p ^ (m + 1)) d + (c + c2))
          (qarc p m (p ^ (m + 1)) (j * d) + qarc p m (p ^ (m + 1)) d + c2) := by
        have heq3 : (j + 1) * qarc p m (p ^ (m + 1)) d + (c + c2)
            = j * qarc p m (p ^ (m + 1)) d + c + qarc p m (p ^ (m + 1)) d + c2 := by ring
        rw [heq3]; exact hmod2
      exact hgoal.symm

/-- eq. (3), first case: multiplying by `lambda = 1 + p^(m-j)*k` (`j < m`) does not move the
top digit `qarc` of `x` at all when `nu_p(x) > j`, because the correction term is then
divisible by the full modulus `p^(m+1)`. -/
theorem qarc_mul_lam_gt (p j m : ℕ) (hjm : j ≤ m) (k x : ℕ) (hvx : j < nu p x) :
    qarc p m (p ^ (m + 1)) ((1 + p ^ (m - j) * k) * x) = qarc p m (p ^ (m + 1)) x := by
  set i := nu p x with hidef
  have hi : p ^ i ∣ x := by rw [hidef]; unfold nu; exact pow_padicValNat_dvd
  obtain ⟨w, hw⟩ := hi
  have hval : (1 + p ^ (m - j) * k) * x
      = x + p ^ (m + 1) * (k * w * p ^ (i - j - 1)) := by
    have h1 : (1 + p ^ (m - j) * k) * x = x + p ^ (m - j) * k * x := by ring
    rw [h1, hw]
    have hexp : m - j + i = (m + 1) + (i - j - 1) := by omega
    have h2 : p ^ (m - j) * k * (p ^ i * w)
        = p ^ (m - j + i) * (k * w) := by rw [pow_add]; ring
    rw [h2, hexp, pow_add]; ring
  rw [hval]
  exact qarc_periodic p m (p ^ (m + 1)) x _

theorem qarc_mul_lam_eq (p j m : ℕ) (hp : p.Prime) (hjm : j ≤ m) (k : ℕ) (hk : k < p)
    (x : ℕ) (hvx : nu p x = j) :
    qarc p m (p ^ (m + 1)) ((1 + p ^ (m - j) * k) * x)
      = (qarc p m (p ^ (m + 1)) x + k * rp p x) % p := by
  set i := nu p x with hidef
  have hi : p ^ i ∣ x := by rw [hidef]; unfold nu; exact pow_padicValNat_dvd
  obtain ⟨z, hz⟩ := hi
  -- `hvx` reads `i = j` after `set` folded `nu p x` to `i`; rewrite `hz` to use `j` directly,
  -- BEFORE ever using it to rewrite `x` (avoids re-creating a `nu p x` subterm out of `x`'s own
  -- expansion, which was the exact bug in the first (broken) attempt at this lemma).
  rw [hvx] at hz
  have hz0 : rp p x = z % p := by
    unfold rp
    rw [show nu p x = j from hidef ▸ hvx, hz, Nat.mul_div_cancel_left z (pow_pos hp.pos j)]
  have hval : (1 + p ^ (m - j) * k) * x = x + p ^ m * (k * z) := by
    have h1 : (1 + p ^ (m - j) * k) * x = x + p ^ (m - j) * k * x := by ring
    rw [h1, hz]
    have hexp : p ^ (m - j) * p ^ j = p ^ m := by rw [← pow_add]; congr 1; omega
    have h2 : p ^ (m - j) * k * (p ^ j * z) = p ^ m * (k * z) := by
      calc p ^ (m - j) * k * (p ^ j * z) = (p ^ (m - j) * p ^ j) * (k * z) := by ring
        _ = p ^ m * (k * z) := by rw [hexp]
    rw [h2]
  rw [hval]
  set e := (k * z) % p with he
  have hsplit : x + p ^ m * (k * z) = (x + p ^ m * e) + (p ^ (m + 1)) * (k * z / p) := by
    have hcz : k * z = p * (k * z / p) + e := (Nat.div_add_mod (k * z) p).symm
    have h3 : p ^ m * (p * (k * z / p) + e) = p ^ m * e + p ^ (m + 1) * (k * z / p) := by
      rw [pow_succ]; ring
    calc x + p ^ m * (k * z) = x + p ^ m * (p * (k * z / p) + e) := by rw [← hcz]
      _ = (x + p ^ m * e) + p ^ (m + 1) * (k * z / p) := by rw [h3]; ring
  rw [hsplit, qarc_periodic, qarc_add_topmul p m hp.pos x e (Nat.mod_lt _ hp.pos)]
  have hemod : e = (k * rp p x) % p := by
    rw [he, hz0, Nat.mul_mod, Nat.mod_eq_of_lt hk]
  have hfin : Nat.ModEq p e (k * rp p x) := by
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt (he ▸ Nat.mod_lt (k * z) hp.pos : e < p)]
    exact hemod
  exact Nat.ModEq.add_left _ hfin

/-- eq. (2): multiplying by a unit `lam` (coprime to `p`) does not change the `p`-adic
valuation. Needed to reduce `nu_p(lam * d)` back to `nu_p(d)` when composing several
`Lam j m p`-multipliers across levels in Lemma 2's induction (each factor is itself coprime to
`p`, so any partial product is too). -/
theorem nu_mul_coprime (p lam x : ℕ) [Fact p.Prime] (hlam : Nat.Coprime lam p)
    (hlam0 : lam ≠ 0) (hx0 : x ≠ 0) :
    nu p (lam * x) = nu p x := by
  unfold nu
  rw [padicValNat.mul hlam0 hx0]
  have hp : p.Prime := (inferInstance : Fact p.Prime).out
  have hndvd : ¬ p ∣ lam := hp.coprime_iff_not_dvd.mp hlam.symm
  have : padicValNat p lam = 0 := padicValNat.eq_zero_of_not_dvd hndvd
  omega

/-- `rp p x` (the leading nonzero base-`p` digit) is genuinely coprime to `p` for `x ≠ 0`: this
is what makes it "leading nonzero" (not just "some digit"), and is exactly what makes the
per-level shift `k ↦ (a + k * rp p x) % p` a bijection below (`injOn_shift_scale`), which is the
engine of the union-bound / pigeonhole step in `primeFiltering`. -/
theorem rp_coprime (p x : ℕ) (hp : p.Prime) (hx : x ≠ 0) : Nat.Coprime (rp p x) p := by
  haveI : Fact p.Prime := ⟨hp⟩
  set i := nu p x with hidef
  have hdvd : p ^ i ∣ x := by rw [hidef]; unfold nu; exact pow_padicValNat_dvd
  obtain ⟨w, hw⟩ := hdvd
  have hndvd : ¬ p ∣ w := by
    intro hpw
    obtain ⟨w', hw'⟩ := hpw
    have hcontra : p ^ (padicValNat p x + 1) ∣ x := by
      refine ⟨w', ?_⟩
      rw [show padicValNat p x = i from hidef, hw, hw', pow_succ]; ring
    exact pow_succ_padicValNat_not_dvd hx hcontra
  have hrpw : rp p x = w % p := by
    unfold rp
    rw [show nu p x = i from hidef, hw, Nat.mul_div_cancel_left w (pow_pos hp.pos i)]
  rw [hrpw]
  have hcw : Nat.Coprime w p := ((hp.coprime_iff_not_dvd).mpr hndvd).symm
  have hgcd : Nat.gcd p w = Nat.gcd (w % p) p := Nat.gcd_rec p w
  unfold Nat.Coprime at hcw ⊢
  rw [Nat.gcd_comm] at hcw
  rwa [hgcd] at hcw

theorem rp_reflect (p k d : ℕ) (hp : p.Prime) (hk : 0 < k)
    (hdpos : 0 < d) (hdlt : d < p ^ k) (hd : ¬ p ∣ d) :
    rp p (p ^ k - d) = p - rp p d := by
  have hp0 : 0 < p := hp.pos
  have hnud : nu p d = 0 := padicValNat.eq_zero_of_not_dvd hd
  have hrpd : rp p d = d % p := by unfold rp; rw [hnud]; simp
  have hpk : p ∣ p ^ k := dvd_pow_self p (by omega)
  have hdle : d ≤ p ^ k := le_of_lt hdlt
  have hdndvd : ¬ p ∣ (p ^ k - d) := by
    intro hcon
    exact hd ((Nat.dvd_sub_iff_right hdle hpk).mp hcon)
  have hnud' : nu p (p ^ k - d) = 0 := padicValNat.eq_zero_of_not_dvd hdndvd
  have hrpd' : rp p (p ^ k - d) = (p ^ k - d) % p := by unfold rp; rw [hnud']; simp
  rw [hrpd', hrpd]
  -- Now a pure mod-`p` computation: `p ∣ p^k`, `0 < d % p < p`, `d ≤ p^k`, conclude
  -- `(p^k - d) % p = p - d % p`.
  have hdmodpos : 0 < d % p := Nat.pos_of_ne_zero (fun h0 => hd ((Nat.dvd_iff_mod_eq_zero).mpr h0))
  have hdmodlt : d % p < p := Nat.mod_lt _ hp0
  set r := (p ^ k - d) % p with hrdef
  have hrlt : r < p := Nat.mod_lt _ hp0
  have hsum : (p ^ k - d) + d = p ^ k := Nat.sub_add_cancel hdle
  have hmod0 : (p ^ k) % p = 0 := (Nat.dvd_iff_mod_eq_zero).mp hpk
  have key : (r + d % p) % p = 0 := by
    have h1 : ((p ^ k - d) + d) % p = ((p ^ k - d) % p + d % p) % p := Nat.add_mod _ _ _
    rw [hsum, hmod0, ← hrdef] at h1
    omega
  have hdvdsum : p ∣ (r + d % p) := (Nat.dvd_iff_mod_eq_zero).mpr key
  obtain ⟨c, hc⟩ := hdvdsum
  have hbound2 : r + d % p < 2 * p := by omega
  have hcpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · exfalso; rw [h0, mul_zero] at hc; omega
    · exact h0
  have hclt2 : c < 2 := by
    by_contra hcon
    push_neg at hcon
    have : p * 2 ≤ p * c := Nat.mul_le_mul_left p hcon
    omega
  have hc1 : c = 1 := by omega
  rw [hc1, mul_one] at hc
  omega

/-- The per-level shift-and-scale map `k ↦ (a + k * c) % p` is injective on `Finset.range p`
when `c` is coprime to `p`. This is the abstract bijection behind eq. (3)'s "shifts the top digit
by `k * r_p(x)`": composing it with the union bound below (`exists_good_k`) is exactly the
pigeonhole step the paper's Lemma 2 induction needs at every level, general and top alike. -/
theorem injOn_shift_scale (p a c : ℕ) (hp : p.Prime) (hc : Nat.Coprime c p) :
    Set.InjOn (fun k => (a + k * c) % p) (Finset.range p) := by
  intro k1 hk1 k2 hk2 heq
  simp only [Finset.coe_range, Set.mem_Iio] at hk1 hk2
  simp only at heq
  have hmod : (a + k1 * c) ≡ (a + k2 * c) [MOD p] := heq
  have hmod2 : k1 * c ≡ k2 * c [MOD p] := (Nat.ModEq.add_left_cancel' a) hmod
  have hmod3 : k1 ≡ k2 [MOD p] := Nat.ModEq.cancel_right_of_coprime (by rwa [Nat.gcd_comm]) hmod2
  have : k1 % p = k2 % p := hmod3
  rwa [Nat.mod_eq_of_lt hk1, Nat.mod_eq_of_lt hk2] at this

theorem exists_good_k (K D' : Finset ℕ) (F : ℕ → Finset ℕ) (res : ℕ → ℕ → ℕ)
    (hinj : ∀ d ∈ D', Set.InjOn (res d) K)
    (hbound : (∑ d ∈ D', (F d).card) < K.card) :
    ∃ k ∈ K, ∀ d ∈ D', res d k ∉ F d := by
  classical
  set Bad : ℕ → Finset ℕ := fun d => K.filter (fun k => res d k ∈ F d) with hBaddef
  have hBadsub : ∀ d, Bad d ⊆ K := fun d => Finset.filter_subset _ _
  have hcard : ∀ d ∈ D', (Bad d).card ≤ (F d).card := by
    intro d hd
    have hsub : (Bad d).image (res d) ⊆ F d := by
      intro y hy
      simp only [Finset.mem_image, hBaddef, Finset.mem_filter] at hy
      obtain ⟨k, ⟨_, hk2⟩, hk3⟩ := hy
      rwa [← hk3]
    have hinjd : Set.InjOn (res d) (Bad d) := (hinj d hd).mono (hBadsub d)
    calc (Bad d).card = ((Bad d).image (res d)).card :=
          (Finset.card_image_of_injOn hinjd).symm
      _ ≤ (F d).card := Finset.card_le_card hsub
  have hunion : (D'.biUnion Bad).card ≤ ∑ d ∈ D', (Bad d).card := Finset.card_biUnion_le
  have hunion2 : (D'.biUnion Bad).card ≤ ∑ d ∈ D', (F d).card :=
    le_trans hunion (Finset.sum_le_sum hcard)
  have hlt : (D'.biUnion Bad).card < K.card := lt_of_le_of_lt hunion2 hbound
  have hsubK : D'.biUnion Bad ⊆ K := by
    intro k hk
    simp only [Finset.mem_biUnion] at hk
    obtain ⟨d, _, hk2⟩ := hk
    exact hBadsub d hk2
  have hne : (K \ D'.biUnion Bad).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsubK]
    omega
  obtain ⟨k, hk⟩ := hne
  rw [Finset.mem_sdiff] at hk
  refine ⟨k, hk.1, ?_⟩
  intro d hd hcontra
  apply hk.2
  simp only [Finset.mem_biUnion]
  exact ⟨d, hd, by simp [hBaddef, hk.1, hcontra]⟩

/-- Any element of `LamTop p` is automatically coprime to `p` (a prime cannot have a nonzero
divisor strictly below itself). Small fact used to discharge the `Coprime` obligation at the top
level of the induction below. -/
theorem LamTop_coprime (p : ℕ) (hp : p.Prime) (lam : ℕ) (hlam : lam ∈ LamTop p) :
    Nat.Coprime lam p := by
  rw [mem_LamTop] at hlam
  have hndvd : ¬ p ∣ lam := by
    intro hd
    have hle := Nat.le_of_dvd (by omega) hd
    omega
  exact Nat.coprime_comm.mp ((hp.coprime_iff_not_dvd).mpr hndvd)

/-- Base case (top level `j = m`) of the descending induction: a coprime multiplier handling
level `m` alone, extracted from the top-level budget `htop` via the generic pigeonhole lemma
`exists_good_k` with search space `LamTop p` (size `p - 1`, matching `htop`'s `p - 2` bound with
one to spare). -/
theorem primeFiltering_top (p : ℕ) (hp : p.Prime) (D : Finset ℕ) (F : ℕ → Finset ℕ) (m N : ℕ)
    (hN : N = p ^ (m + 1)) (hposD : ∀ d ∈ Dlevel p D m, 0 < d)
    (htop : (∑ d ∈ Dlevel p D m, (F d).card) ≤ p - 2) :
    ∃ lam : ℕ, lam ∈ LamTop p ∧ ∀ d ∈ Dlevel p D m, qarc p m N (lam * d) ∉ F d := by
  subst hN
  have hplt2 : 2 ≤ p := hp.two_le
  set K := Finset.range (p - 1) with hKdef
  have hbound : (∑ d ∈ Dlevel p D m, (F d).card) < K.card := by
    rw [hKdef, Finset.card_range]; omega
  have hinj : ∀ d ∈ Dlevel p D m,
      Set.InjOn (fun k => (qarc p m (p ^ (m + 1)) d + k * rp p d) % p) K := by
    intro d hd
    have hd0 : d ≠ 0 := (hposD d hd).ne'
    have hcop : Nat.Coprime (rp p d) p := rp_coprime p d hp hd0
    exact (injOn_shift_scale p (qarc p m (p ^ (m + 1)) d) (rp p d) hp hcop).mono
      (by intro x hx; simp only [hKdef, Finset.coe_range, Set.mem_Iio] at hx ⊢; omega)
  obtain ⟨k, hk, hgood⟩ := exists_good_k K (Dlevel p D m) F
    (fun d k => (qarc p m (p ^ (m + 1)) d + k * rp p d) % p) hinj hbound
  have hklt : k < p - 1 := by rwa [hKdef, Finset.mem_range] at hk
  refine ⟨k + 1, ?_, ?_⟩
  · rw [mem_LamTop]; omega
  · intro d hd
    have hlevel : nu p d = m := (Finset.mem_filter.mp hd).2
    have heq : qarc p m (p ^ (m + 1)) ((1 + p ^ (m - m) * k) * d) = (qarc p m (p ^ (m + 1)) d + k * rp p d) % p :=
      qarc_mul_lam_eq p m m hp le_rfl k (by omega) d hlevel
    have hval : (1 + p ^ (m - m) * k) = k + 1 := by
      rw [Nat.sub_self, pow_zero, one_mul]; ring
    rw [hval] at heq
    rw [heq]
    exact hgood d hd

/-- Single inductive step: extends a coprime multiplier `lam0` valid for all levels `≥ r`
(`0 < r ≤ m`) to one valid for all levels `≥ r - 1`, using the level budget `hlevels` at
`j = r - 1` (which is `< m` since `r ≤ m`). This is the general (non-top) case of eq. (3),
`qarc_mul_lam_gt`/`qarc_mul_lam_eq`, combined via `exists_good_k` on search space `Finset.range p`
(the parameter `k` indexing `Lam j m p` directly, size `p`, matching `hlevels`'s `p - 1` bound). -/
theorem primeFiltering_step (p : ℕ) (hp : p.Prime) (D : Finset ℕ) (hpos : ∀ d ∈ D, 0 < d)
    (F : ℕ → Finset ℕ) (m N : ℕ) (hN : N = p ^ (m + 1)) (r : ℕ) (hr : 0 < r) (hrm : r ≤ m)
    (hlevels : (∑ d ∈ Dlevel p D (r - 1), (F d).card) ≤ p - 1)
    (lam0 : ℕ) (hlam0ne : lam0 ≠ 0) (hlam0cop : Nat.Coprime lam0 p)
    (hlam0 : ∀ d ∈ D, r ≤ nu p d → qarc p m N (lam0 * d) ∉ F d) :
    ∃ lam : ℕ, lam ≠ 0 ∧ Nat.Coprime lam p ∧
      ∀ d ∈ D, r - 1 ≤ nu p d → qarc p m N (lam * d) ∉ F d := by
  subst hN
  haveI : Fact p.Prime := ⟨hp⟩
  have hppos := hp.pos
  set j := r - 1 with hjdef
  have hjm : j < m := by omega
  set K := Finset.range p with hKdef
  have hbound : (∑ d ∈ Dlevel p D j, (F d).card) < K.card := by
    rw [hKdef, Finset.card_range]; omega
  have hinj : ∀ d ∈ Dlevel p D j,
      Set.InjOn (fun k => (qarc p m (p ^ (m + 1)) (lam0 * d) + k * rp p (lam0 * d)) % p) K := by
    intro d hd
    have hdpos : 0 < d := hpos d (Finset.mem_filter.mp hd).1
    have hcop : Nat.Coprime (rp p (lam0 * d)) p :=
      rp_coprime p (lam0 * d) hp (Nat.mul_ne_zero hlam0ne hdpos.ne')
    exact injOn_shift_scale p _ _ hp hcop
  obtain ⟨k, hk, hgood⟩ := exists_good_k K (Dlevel p D j) F
    (fun d k => (qarc p m (p ^ (m + 1)) (lam0 * d) + k * rp p (lam0 * d)) % p) hinj hbound
  have hklt : k < p := by rwa [hKdef, Finset.mem_range] at hk
  have hdvdp : p ∣ p ^ (m - j) := dvd_pow_self p (show m - j ≠ 0 by omega)
  obtain ⟨w, hw⟩ := hdvdp
  have hcopfactor : Nat.Coprime (1 + p ^ (m - j) * k) p := by
    have hdvd2 : p ∣ p ^ (m - j) * k := by rw [hw]; exact ⟨w * k, by ring⟩
    have hndvd : ¬ p ∣ (1 + p ^ (m - j) * k) := by
      intro hc
      have hp1 : p ∣ (1 : ℕ) :=
        (Nat.dvd_add_right hdvd2).mp (by rwa [Nat.add_comm] at hc)
      have := Nat.le_of_dvd (by norm_num) hp1
      have := hp.two_le
      omega
    exact Nat.coprime_comm.mp ((hp.coprime_iff_not_dvd).mpr hndvd)
  refine ⟨(1 + p ^ (m - j) * k) * lam0, ?_,
      Nat.coprime_mul_iff_left.mpr ⟨hcopfactor, hlam0cop⟩, ?_⟩
  · exact Nat.mul_ne_zero (by omega) hlam0ne
  · intro d hd hnud
    rcases lt_or_ge j (nu p d) with hgt | hle
    · have hnu : nu p (lam0 * d) = nu p d :=
        nu_mul_coprime p lam0 d hlam0cop hlam0ne (hpos d hd).ne'
      have hval : qarc p m (p ^ (m + 1)) (((1 + p ^ (m - j) * k) * lam0) * d) = qarc p m (p ^ (m + 1)) (lam0 * d) := by
        rw [mul_assoc]
        exact qarc_mul_lam_gt p j m (le_of_lt hjm) k (lam0 * d) (hnu ▸ hgt)
      rw [hval]
      exact hlam0 d hd (by omega)
    · have hlevel : nu p d = j := by omega
      have hnu : nu p (lam0 * d) = j :=
        (nu_mul_coprime p lam0 d hlam0cop hlam0ne (hpos d hd).ne').trans hlevel
      have hval : qarc p m (p ^ (m + 1)) (((1 + p ^ (m - j) * k) * lam0) * d)
          = (qarc p m (p ^ (m + 1)) (lam0 * d) + k * rp p (lam0 * d)) % p := by
        rw [mul_assoc]
        exact qarc_mul_lam_eq p j m hp (le_of_lt hjm) k hklt (lam0 * d) hnu
      rw [hval]
      exact hgood d (Finset.mem_filter.mpr ⟨hd, hlevel⟩)

theorem primeFiltering_aux (p : ℕ) (hp : p.Prime) (D : Finset ℕ) (hDne : D.Nonempty)
    (hpos : ∀ d ∈ D, 0 < d) (F : ℕ → Finset ℕ) (m : ℕ) (hm : m = D.sup (nu p)) (N : ℕ)
    (hN : N = p ^ (m + 1)) (hlevels : ∀ j < m, (∑ d ∈ Dlevel p D j, (F d).card) ≤ p - 1)
    (htop : (∑ d ∈ Dlevel p D m, (F d).card) ≤ p - 2) :
    ∀ t ≤ m, ∃ lam : ℕ, lam ≠ 0 ∧ Nat.Coprime lam p ∧
      ∀ d ∈ D, m - t ≤ nu p d → qarc p m N (lam * d) ∉ F d := by
  intro t
  induction t with
  | zero =>
    intro _
    obtain ⟨lam, hlamtop, hgood⟩ := primeFiltering_top p hp D F m N hN
      (fun d hd => hpos d (Finset.mem_filter.mp hd).1) htop
    refine ⟨lam, by rw [mem_LamTop] at hlamtop; omega, LamTop_coprime p hp lam hlamtop, ?_⟩
    intro d hd hnud
    simp only [Nat.sub_zero] at hnud
    have hdle : nu p d ≤ m := hm ▸ Finset.le_sup hd
    have hlevel : nu p d = m := le_antisymm hdle hnud
    exact hgood d (Finset.mem_filter.mpr ⟨hd, hlevel⟩)
  | succ t ih =>
    intro htm1
    have htm : t ≤ m := by omega
    obtain ⟨lam0, hlam0ne, hlam0cop, hlam0⟩ := ih htm
    obtain ⟨lam, hlamne, hlamcop, hgood⟩ := primeFiltering_step p hp D hpos F m N hN (m - t)
      (by omega) (by omega)
      (by
        have : m - t - 1 = m - (t + 1) := by omega
        rw [this]; exact hlevels (m - (t + 1)) (by omega))
      lam0 hlam0ne hlam0cop hlam0
    refine ⟨lam, hlamne, hlamcop, ?_⟩
    intro d hd hnud
    have heq : m - t - 1 = m - (t + 1) := by omega
    rw [heq] at hgood
    exact hgood d hd hnud

theorem primeFiltering (p : ℕ) (hp : p.Prime) (D : Finset ℕ) (hDne : D.Nonempty)
    (hpos : ∀ d ∈ D, 0 < d) (F : ℕ → Finset ℕ)
    (m : ℕ) (hm : m = D.sup (nu p)) (N : ℕ) (hN : N = p ^ (m + 1))
    (hlevels : ∀ j < m, (∑ d ∈ Dlevel p D j, (F d).card) ≤ p - 1)
    (htop : (∑ d ∈ Dlevel p D m, (F d).card) ≤ p - 2) :
    ∃ lam : ℕ, Nat.Coprime lam p ∧ ∀ d ∈ D, qarc p m N (lam * d) ∉ F d := by
  obtain ⟨lam, hlamne, hlamcop, hgood⟩ :=
    primeFiltering_aux p hp D hDne hpos F m hm N hN hlevels htop m le_rfl
  refine ⟨lam, hlamcop, ?_⟩
  intro d hd
  exact hgood d hd (by omega)

/-- `qarc` is literally the top base-`p` digit of `d mod N` (the outer `% p` in its definition
is redundant, since `(d mod N)/p^m < p` already): this is the identity that lets us reason about
`d mod N` and `N - d mod N` directly in terms of `qarc`. -/
theorem qarc_eq_div (p m N d : ℕ) (hp : 0 < p) (hN : N = p ^ (m + 1)) :
    qarc p m N d = (d % N) / p ^ m := by
  unfold qarc
  have hlt : d % N < N := Nat.mod_lt _ (by rw [hN]; positivity)
  have h1 : (d % N) / p ^ m < p := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos hp m), mul_comm]
    calc d % N < N := hlt
      _ = p ^ m * p := by rw [hN, pow_succ]
  exact Nat.mod_eq_of_lt h1

theorem qarc_reflect (p m N d : ℕ) (hp : p.Prime) (hm : 0 < m) (hN : N = p ^ (m + 1))
    (hdpos : 0 < d) (hdlt : d < N) (hd : ¬ p ∣ d) :
    qarc p m N (N - d) = (p - 1) - qarc p m N d := by
  have hp0 : 0 < p := hp.pos
  have hp2 : 2 ≤ p := hp.two_le
  have hApos : 0 < p ^ m := pow_pos hp0 m
  have hNeq : N = p ^ m * p := by rw [hN, pow_succ]
  have hqd : qarc p m N d = d / p ^ m := by
    have h := qarc_eq_div p m N d hp0 hN
    rwa [Nat.mod_eq_of_lt hdlt] at h
  have hNdlt : N - d < N := by omega
  have hqNd : qarc p m N (N - d) = (N - d) / p ^ m := by
    have h := qarc_eq_div p m N (N - d) hp0 hN
    rwa [Nat.mod_eq_of_lt hNdlt] at h
  obtain ⟨q, rem, hdecomp, hremlt⟩ : ∃ q rem, d = p ^ m * q + rem ∧ rem < p ^ m :=
    ⟨d / p ^ m, d % p ^ m, (Nat.div_add_mod d (p ^ m)).symm, Nat.mod_lt _ hApos⟩
  have hqeq : d / p ^ m = q := by
    rw [hdecomp, show p ^ m * q + rem = rem + p ^ m * q from by ring,
      Nat.add_mul_div_left _ _ hApos, Nat.div_eq_of_lt hremlt, zero_add]
  rw [hqeq] at hqd
  have hqltp : q < p := by
    by_contra hcon
    push_neg at hcon
    have hle : p ^ m * p ≤ p ^ m * q := Nat.mul_le_mul_left _ hcon
    omega
  have hremne : rem ≠ 0 := by
    intro hrem0
    apply hd
    have hAdvd : p ^ m ∣ d := ⟨q, by rw [hdecomp, hrem0, add_zero]⟩
    have hpdvdA : p ∣ p ^ m := dvd_pow_self p (by omega)
    exact hpdvdA.trans hAdvd
  have hlow : p ^ m * ((p - 1) - q) ≤ N - d := by
    have h1 : p ^ m * ((p - 1) - q) + p ^ m * q = p ^ m * (p - 1) := by
      rw [← Nat.mul_add]; congr 1; omega
    have h2 : p ^ m * (p - 1) + p ^ m = N := by
      have h3 : p ^ m * (p - 1) + p ^ m * 1 = p ^ m * p := by
        rw [← Nat.mul_add]; congr 1; omega
      rw [mul_one] at h3; omega
    omega
  have hhigh : N - d < p ^ m * ((p - 1) - q) + p ^ m := by
    have h1 : p ^ m * ((p - 1) - q) + p ^ m * q = p ^ m * (p - 1) := by
      rw [← Nat.mul_add]; congr 1; omega
    have h2 : p ^ m * (p - 1) + p ^ m = N := by
      have h3 : p ^ m * (p - 1) + p ^ m * 1 = p ^ m * p := by
        rw [← Nat.mul_add]; congr 1; omega
      rw [mul_one] at h3; omega
    omega
  rw [hqNd, hqd]
  rw [mul_comm] at hlow hhigh
  have hhigh' : N - d < (p - 1 - q + 1) * p ^ m := by
    rw [add_mul, one_mul]; exact hhigh
  exact (Nat.div_eq_of_lt_le hlow hhigh')

/-- Generic bridge from a modular "far from both `0` and `Q`" bound to a real `nearestIntDist`
bound at the rational point `a / Q`. Contrapositive of `nearestIntDist_div_lt_iff`. -/
theorem nearestIntDist_ge_of_min (a : ℤ) (Q : ℕ) (hQ : 0 < Q) (δ : ℝ)
    (h : δ * (Q : ℝ) ≤ min (((a % (Q : ℤ) : ℤ) : ℝ)) ((Q : ℝ) - ((a % (Q : ℤ) : ℤ) : ℝ))) :
    δ ≤ nearestIntDist ((a : ℝ) / (Q : ℝ)) := by
  rw [← not_lt]
  intro hc
  rw [nearestIntDist_div_lt_iff a Q hQ δ] at hc
  linarith

/-- **Bridge lemma, mid-level case.** If `qarc p m N d` avoids both `0` and `p - 1` (the forbidden
set `F d = {0, p-1}` of Corollary 3), then `d`'s residue mod `N` is at distance `>= p^m = N/p`
from both `0` and `N`, hence `nearestIntDist (d/N) >= 1/p`. This is the mid-level half of the
digit-to-real bridge (paper, Corollary 3, general levels `< i0`); the erosion from lower digits
(`rem < p^m`) is exactly why BOTH endpoints `0` and `p-1` must be excluded here, not just `0`. -/
theorem qarc_bridge_mid (p m N d : ℕ) (hp : p.Prime) (hN : N = p ^ (m + 1))
    (h0 : qarc p m N d ≠ 0) (h1 : qarc p m N d ≠ p - 1) :
    (1 / (p : ℝ)) ≤ nearestIntDist ((d : ℝ) / (N : ℝ)) := by
  have hp0 : 0 < p := hp.pos
  have hp2 : 2 ≤ p := hp.two_le
  have hpm : 0 < p ^ m := pow_pos hp0 m
  have hqeq : qarc p m N d = (d % N) / p ^ m := qarc_eq_div p m N d hp0 hN
  set q := (d % N) / p ^ m with hqdef
  set rem := (d % N) % p ^ m with hremdef
  have hdecomp : d % N = p ^ m * q + rem := (Nat.div_add_mod (d % N) (p ^ m)).symm
  have hremlt : rem < p ^ m := Nat.mod_lt _ hpm
  have hqltp : q < p := by
    have : qarc p m N d < p := by unfold qarc; exact Nat.mod_lt _ hp0
    rwa [hqeq] at this
  rw [hqeq] at h0 h1
  have hq1 : 1 ≤ q := by omega
  have hqp2 : q + 1 ≤ p - 1 := by omega
  -- key inequality: d % N + p^m ≤ N, giving both p^m ≤ d%N and p^m ≤ N - d%N
  have e1 : p ^ m * (q + 1) ≤ p ^ m * (p - 1) := Nat.mul_le_mul_left _ hqp2
  have e2 : p ^ m * (q + 1) = p ^ m * q + p ^ m := by ring
  have e3 : p ^ m * (p - 1) + p ^ m = p ^ m * p := by
    have hpe : (p - 1) + 1 = p := by omega
    calc p ^ m * (p - 1) + p ^ m = p ^ m * ((p - 1) + 1) := by ring
      _ = p ^ m * p := by rw [hpe]
  have hkey : d % N + p ^ m ≤ N := by
    rw [hdecomp, hN, pow_succ]
    omega
  have e0 : p ^ m ≤ p ^ m * q := by
    calc p ^ m = p ^ m * 1 := (mul_one _).symm
      _ ≤ p ^ m * q := Nat.mul_le_mul_left _ hq1
  have hle1 : p ^ m ≤ d % N := by
    calc p ^ m ≤ p ^ m * q := e0
      _ ≤ p ^ m * q + rem := Nat.le_add_right _ _
      _ = d % N := hdecomp.symm
  have hNlt : d % N < N := Nat.mod_lt _ (by rw [hN]; positivity)
  have hle2 : p ^ m ≤ N - d % N := Nat.le_sub_of_add_le' hkey
  have hbridge : (1 / (p : ℝ)) * (N : ℝ) ≤
      min (((d : ℤ) % (N : ℤ) : ℝ)) ((N : ℝ) - (((d : ℤ) % (N : ℤ) : ℤ) : ℝ)) := by
    have hcast : ((d : ℤ) % (N : ℤ) : ℤ) = ((d % N : ℕ) : ℤ) := (Int.natCast_mod d N).symm
    rw [hcast]
    have hNp : (1 / (p : ℝ)) * (N : ℝ) = (p ^ m : ℝ) := by
      rw [hN, pow_succ]; push_cast; field_simp
    rw [hNp, le_min_iff]
    constructor
    · exact_mod_cast hle1
    · have hcast2 : ((N - d % N : ℕ) : ℝ) = (N : ℝ) - (d % N : ℝ) := by
        exact_mod_cast Nat.cast_sub (le_of_lt hNlt)
      have hgoal : (p ^ m : ℝ) ≤ (N : ℝ) - ((d % N : ℕ) : ℝ) := by
        rw [← hcast2]; exact_mod_cast hle2
      exact_mod_cast hgoal
  have hNpos : 0 < N := by rw [hN]; positivity
  have := nearestIntDist_ge_of_min (d : ℤ) N hNpos (1 / (p : ℝ)) hbridge
  simpa using this

theorem qarc_top_ne_zero (p m N d : ℕ) (hp : p.Prime) (hN : N = p ^ (m + 1)) (hd : d ≠ 0)
    (hlevel : nu p d = m) : qarc p m N d ≠ 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp0 : 0 < p := hp.pos
  have hdvd : p ^ m ∣ d := by rw [← hlevel]; unfold nu; exact pow_padicValNat_dvd
  obtain ⟨w, hw⟩ := hdvd
  have hndvd : ¬ p ∣ w := by
    intro hpw
    obtain ⟨w', hw'⟩ := hpw
    have hcontra : p ^ (m + 1) ∣ d := ⟨w', by rw [hw, hw', pow_succ]; ring⟩
    exact pow_succ_padicValNat_not_dvd hd (hlevel ▸ hcontra)
  have hqeq : qarc p m N d = w % p := by
    rw [qarc_eq_div p m N d hp0 hN, hw, hN, pow_succ, Nat.mul_mod_mul_left,
      Nat.mul_div_cancel_left _ (pow_pos hp0 m)]
  rw [hqeq]
  intro hcontra
  exact hndvd (Nat.dvd_of_mod_eq_zero hcontra)

/-- **Bridge lemma, top-level case.** If `nu_p d = m` (`d` sits exactly at the top level), then
`nearestIntDist (d/N) >= 1/p` automatically, with no hypothesis on `F d` at all: since `d mod N`
is then an exact multiple of `p^m` (`rem = 0`), there is no erosion from lower digits, so a single
nonzero digit (`qarc_top_ne_zero`) already suffices — unlike the mid-level case, which needs both
endpoints excluded. -/
theorem qarc_bridge_top (p m N d : ℕ) (hp : p.Prime) (hN : N = p ^ (m + 1)) (hd : d ≠ 0)
    (hlevel : nu p d = m) : (1 / (p : ℝ)) ≤ nearestIntDist ((d : ℝ) / (N : ℝ)) := by
  have hp0 : 0 < p := hp.pos
  have h0 : qarc p m N d ≠ 0 := qarc_top_ne_zero p m N d hp hN hd hlevel
  have hqltp : qarc p m N d < p := by unfold qarc; exact Nat.mod_lt _ hp0
  rcases eq_or_ne (qarc p m N d) (p - 1) with h1 | h1
  · -- q = p - 1: still fine, since rem = 0 exactly (no erosion), redo the min bound directly
    have hdvd : p ^ m ∣ d := by rw [← hlevel]; unfold nu; exact pow_padicValNat_dvd
    obtain ⟨w, hw⟩ := hdvd
    have hqeq : qarc p m N d = (d % N) / p ^ m := qarc_eq_div p m N d hp0 hN
    have hrem0 : (d % N) % p ^ m = 0 := by
      rw [hw, hN, pow_succ, Nat.mul_mod_mul_left]
      exact Nat.mul_mod_right _ _
    have hdecomp : d % N = qarc p m N d * p ^ m := by
      rw [hqeq]
      calc d % N = p ^ m * (d % N / p ^ m) + d % N % p ^ m :=
            (Nat.div_add_mod (d % N) (p ^ m)).symm
        _ = p ^ m * (d % N / p ^ m) := by rw [hrem0]; ring
        _ = (d % N / p ^ m) * p ^ m := by ring
    have hNlt : d % N < N := Nat.mod_lt _ (by rw [hN]; positivity)
    have hle1 : p ^ m ≤ d % N := by
      rw [hdecomp]
      have h1le : 1 ≤ qarc p m N d := by omega
      calc p ^ m = 1 * p ^ m := (one_mul _).symm
        _ ≤ qarc p m N d * p ^ m := Nat.mul_le_mul_right _ h1le
    have hle2 : p ^ m ≤ N - d % N := by
      rw [hdecomp]
      have hNval : N = p ^ m * p := by rw [hN, pow_succ]
      have hstep : qarc p m N d * p ^ m + p ^ m ≤ N := by
        calc qarc p m N d * p ^ m + p ^ m = (qarc p m N d + 1) * p ^ m := by ring
          _ ≤ p * p ^ m := Nat.mul_le_mul_right _ (by omega)
          _ = p ^ m * p := by ring
          _ = N := hNval.symm
      exact Nat.le_sub_of_add_le' hstep
    have hbridge : (1 / (p : ℝ)) * (N : ℝ) ≤
        min (((d : ℤ) % (N : ℤ) : ℝ)) ((N : ℝ) - (((d : ℤ) % (N : ℤ) : ℤ) : ℝ)) := by
      have hcast : ((d : ℤ) % (N : ℤ) : ℤ) = ((d % N : ℕ) : ℤ) := (Int.natCast_mod d N).symm
      rw [hcast]
      have hNp : (1 / (p : ℝ)) * (N : ℝ) = (p ^ m : ℝ) := by
        rw [hN, pow_succ]; push_cast; field_simp
      rw [hNp, le_min_iff]
      refine ⟨by exact_mod_cast hle1, ?_⟩
      have hcast2 : ((N - d % N : ℕ) : ℝ) = (N : ℝ) - (d % N : ℝ) := by
        exact_mod_cast Nat.cast_sub (le_of_lt hNlt)
      have hgoal : (p ^ m : ℝ) ≤ (N : ℝ) - ((d % N : ℕ) : ℝ) := by
        rw [← hcast2]; exact_mod_cast hle2
      exact_mod_cast hgoal
    have hNpos : 0 < N := by rw [hN]; positivity
    have := nearestIntDist_ge_of_min (d : ℤ) N hNpos (1 / (p : ℝ)) hbridge
    simpa using this
  · exact qarc_bridge_mid p m N d hp hN h0 h1

theorem primeFilteringCor3Top (p : ℕ) (hp : p.Prime) (D : Finset ℕ) (hDne : D.Nonempty)
    (hpos : ∀ d ∈ D, 0 < d) (m : ℕ) (hm : m = D.sup (nu p))
    (hcard : ∀ j < m, (Dlevel p D j).card ≤ (p - 1) / 2) :
    ∃ t : ℝ, 0 < t ∧ ∀ d ∈ D, (1 / (p : ℝ)) ≤ nearestIntDist (t * d) := by
  haveI : Fact p.Prime := ⟨hp⟩
  set N := p ^ (m + 1) with hN
  set F : ℕ → Finset ℕ := fun d => if nu p d = m then (∅ : Finset ℕ) else ({0, p - 1} : Finset ℕ)
    with hFdef
  have hlevels : ∀ j < m, (∑ d ∈ Dlevel p D j, (F d).card) ≤ p - 1 := by
    intro j hj
    have hFval : ∀ d ∈ Dlevel p D j, F d = ({0, p - 1} : Finset ℕ) := by
      intro d hd
      have hlv : nu p d = j := (Finset.mem_filter.mp hd).2
      simp only [hFdef]
      rw [if_neg (by omega)]
    have hcardF : ∀ d ∈ Dlevel p D j, (F d).card ≤ 2 := by
      intro d hd
      rw [hFval d hd]
      exact (Finset.card_insert_le _ _).trans (by simp)
    calc (∑ d ∈ Dlevel p D j, (F d).card) ≤ ∑ d ∈ Dlevel p D j, 2 :=
          Finset.sum_le_sum hcardF
      _ = 2 * (Dlevel p D j).card := by rw [Finset.sum_const]; ring
      _ ≤ 2 * ((p - 1) / 2) := by
          have := hcard j hj
          omega
      _ ≤ p - 1 := by omega
  have htop : (∑ d ∈ Dlevel p D m, (F d).card) ≤ p - 2 := by
    have hFval : ∀ d ∈ Dlevel p D m, F d = (∅ : Finset ℕ) := by
      intro d hd
      have hlv : nu p d = m := (Finset.mem_filter.mp hd).2
      simp only [hFdef]
      rw [if_pos hlv]
    have : (∑ d ∈ Dlevel p D m, (F d).card) = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      rw [hFval d hd]; simp
    rw [this]
    omega
  obtain ⟨lam, hlamcop, hgood⟩ := primeFiltering p hp D hDne hpos F m hm N hN hlevels htop
  have hlamne : lam ≠ 0 := by
    rintro rfl
    have hgcd : Nat.gcd 0 p = 1 := hlamcop
    rw [Nat.gcd_zero_left] at hgcd
    have hp2 := hp.two_le
    omega
  have hlamR : (0:ℝ) < (lam:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hlamne
  have hNposR : (0:ℝ) < (N:ℝ) := by
    have : 0 < N := by rw [hN]; exact pow_pos hp.pos _
    exact_mod_cast this
  refine ⟨(lam : ℝ) / (N : ℝ), div_pos hlamR hNposR, ?_⟩
  intro d hd
  have hgd := hgood d hd
  have hdpos := hpos d hd
  have hlevel_choice := em (nu p d = m)
  rcases hlevel_choice with hlev | hlev
  · have hnu : nu p (lam * d) = m := by
      have := nu_mul_coprime p lam d hlamcop hlamne hdpos.ne'
      rw [hlev] at this; exact this
    have hbound := qarc_bridge_top p m N (lam * d) hp hN (Nat.mul_ne_zero hlamne hdpos.ne') hnu
    have heq : ((lam : ℝ) / (N : ℝ)) * (d : ℝ) = ((lam * d : ℕ) : ℝ) / (N : ℝ) := by
      push_cast; ring
    rw [heq]; exact hbound
  · have hFd : F d = ({0, p - 1} : Finset ℕ) := by simp only [hFdef]; rw [if_neg hlev]
    rw [hFd] at hgd
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hgd
    have hbound := qarc_bridge_mid p m N (lam * d) hp hN hgd.1 hgd.2
    have heq : ((lam : ℝ) / (N : ℝ)) * (d : ℝ) = ((lam * d : ℕ) : ℝ) / (N : ℝ) := by
      push_cast; ring
    rw [heq]; exact hbound

theorem coprime3_case (x y : ℤ) (hx : ¬ (3 : ℤ) ∣ x) (hy : ¬ (3 : ℤ) ∣ y) :
    (1 / 3 : ℝ) ≤ nearestIntDist ((1 / 3 : ℝ) * x) ∧
    (1 / 3 : ℝ) ≤ nearestIntDist ((1 / 3 : ℝ) * y) := by
  have key : ∀ z : ℤ, ¬ (3 : ℤ) ∣ z → (1 / 3 : ℝ) ≤ nearestIntDist ((1 / 3 : ℝ) * z) := by
    intro z hz
    have h0 : (0:ℤ) ≤ z % 3 := Int.emod_nonneg z (by norm_num)
    have h1 : z % 3 < 3 := Int.emod_lt_of_pos z (by norm_num)
    have hdiv : z = 3 * (z / 3) + z % 3 := (Int.ediv_add_emod z 3).symm ▸ by ring
    have htri : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
    have hz0 : z % 3 ≠ 0 := by
      intro h
      apply hz
      exact Int.dvd_of_emod_eq_zero h
    have heq : (1 / 3 : ℝ) * z = ((z % 3 : ℤ) : ℝ) / 3 + (z / 3 : ℤ) := by
      have hcast : (z : ℝ) = 3 * ((z / 3 : ℤ) : ℝ) + ((z % 3 : ℤ) : ℝ) := by
        exact_mod_cast hdiv
      linarith [hcast]
    rw [heq, nearestIntDist_add_int]
    rcases htri with h | h | h
    · exact absurd h hz0
    · rw [h]
      have : nearestIntDist ((1:ℤ) / 3 : ℝ) = 1 / 3 := by
        have heval : ((1:ℤ):ℝ) / 3 = (1:ℝ) / 3 := by push_cast; ring
        rw [heval]
        unfold nearestIntDist
        rw [Int.fract_eq_self.mpr (by norm_num) ]
        norm_num
      simpa using this.ge
    · rw [h]
      have : nearestIntDist ((2:ℤ) / 3 : ℝ) = 1 / 3 := by
        have heval : ((2:ℤ):ℝ) / 3 = (2:ℝ) / 3 := by push_cast; ring
        rw [heval]
        unfold nearestIntDist
        rw [Int.fract_eq_self.mpr (by norm_num)]
        norm_num
      simpa using this.ge
  exact ⟨key x hx, key y hy⟩

theorem diffValuation3_case (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (hdiff : nu 3 x ≠ nu 3 y) :
    ∃ t : ℝ, 0 < t ∧ (1 / 3 : ℝ) ≤ nearestIntDist (t * x) ∧
      (1 / 3 : ℝ) ≤ nearestIntDist (t * y) := by
  have hxy : x ≠ y := by rintro rfl; exact hdiff rfl
  set D : Finset ℕ := {x, y} with hDdef
  have hDne : D.Nonempty := ⟨x, by simp [hDdef]⟩
  have hposD : ∀ d ∈ D, 0 < d := by
    intro d hd
    simp only [hDdef, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact hx
    · exact hy
  set m := D.sup (nu 3) with hm
  have hcard : ∀ j < m, (Dlevel 3 D j).card ≤ (3 - 1) / 2 := by
    intro j hj
    have hle1 : (Dlevel 3 D j).card ≤ 1 := by
      by_contra hc
      push_neg at hc
      have hsub : Dlevel 3 D j ⊆ D := Finset.filter_subset _ _
      have hcardD : D.card ≤ 2 := by
        rw [hDdef]; exact (Finset.card_insert_le _ _).trans (by simp)
      have heqD : Dlevel 3 D j = D := Finset.eq_of_subset_of_card_le hsub (by omega)
      have hxin : x ∈ Dlevel 3 D j := by rw [heqD]; simp [hDdef]
      have hyin : y ∈ Dlevel 3 D j := by rw [heqD]; simp [hDdef]
      have hxlv : nu 3 x = j := (Finset.mem_filter.mp hxin).2
      have hylv : nu 3 y = j := (Finset.mem_filter.mp hyin).2
      exact hdiff (hxlv.trans hylv.symm)
    omega
  obtain ⟨t, ht0, hgood⟩ :=
    primeFilteringCor3Top 3 (by decide) D hDne hposD m hm hcard
  exact ⟨t, ht0, hgood x (by simp [hDdef]), hgood y (by simp [hDdef])⟩

theorem sameValuation3_case (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (hsame : nu 3 x = nu 3 y) :
    ∃ t : ℝ, 0 < t ∧ (1 / 3 : ℝ) ≤ nearestIntDist (t * x) ∧
      (1 / 3 : ℝ) ≤ nearestIntDist (t * y) := by
  have h3 : Nat.Prime 3 := by decide
  haveI : Fact (Nat.Prime 3) := ⟨h3⟩
  set k := nu 3 x with hk
  have hdvdx : (3:ℕ) ^ k ∣ x := by rw [hk]; exact pow_padicValNat_dvd
  have hdvdy : (3:ℕ) ^ k ∣ y := by rw [hsame]; exact pow_padicValNat_dvd
  obtain ⟨x', hx'eq⟩ := hdvdx
  obtain ⟨y', hy'eq⟩ := hdvdy
  have h3kpos : 0 < (3:ℕ) ^ k := pow_pos (by norm_num) k
  have hx'pos : 0 < x' := by
    rcases Nat.eq_zero_or_pos x' with h | h
    · exfalso; rw [h, mul_zero] at hx'eq; omega
    · exact h
  have hy'pos : 0 < y' := by
    rcases Nat.eq_zero_or_pos y' with h | h
    · exfalso; rw [h, mul_zero] at hy'eq; omega
    · exact h
  have hxdiv : x / 3 ^ k = x' := by rw [hx'eq]; exact Nat.mul_div_cancel_left x' h3kpos
  have hydiv : y / 3 ^ k = y' := by rw [hy'eq]; exact Nat.mul_div_cancel_left y' h3kpos
  have hrpx : rp 3 x = x' % 3 := by unfold rp; rw [← hk, hxdiv]
  have hrpy : rp 3 y = y' % 3 := by unfold rp; rw [← hsame, hydiv]
  have hcopx : Nat.Coprime (x' % 3) 3 := hrpx ▸ rp_coprime 3 x h3 hx.ne'
  have hcopy : Nat.Coprime (y' % 3) 3 := hrpy ▸ rp_coprime 3 y h3 hy.ne'
  have hx'cop : ¬ (3:ℕ) ∣ x' := by
    intro hdvd
    have h0 : x' % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
    rw [h0] at hcopx
    norm_num [Nat.Coprime, Nat.gcd_zero_left] at hcopx
  have hy'cop : ¬ (3:ℕ) ∣ y' := by
    intro hdvd
    have h0 : y' % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
    rw [h0] at hcopy
    norm_num [Nat.Coprime, Nat.gcd_zero_left] at hcopy
  obtain ⟨hb0, hb1⟩ := coprime3_case (x' : ℤ) (y' : ℤ)
    (by exact_mod_cast hx'cop) (by exact_mod_cast hy'cop)
  refine ⟨1 / (3 ^ (k + 1) : ℝ), by positivity, ?_, ?_⟩
  · have hxcast : (x : ℝ) = (3:ℝ) ^ k * (x' : ℝ) := by exact_mod_cast hx'eq
    have heqx : (1 / (3 ^ (k + 1) : ℝ)) * (x : ℝ) = (1 / 3 : ℝ) * (x' : ℝ) := by
      rw [hxcast, pow_succ]
      have h3k0 : (3:ℝ) ^ k ≠ 0 := by positivity
      field_simp
    rw [heqx]
    exact_mod_cast hb0
  · have hycast : (y : ℝ) = (3:ℝ) ^ k * (y' : ℝ) := by exact_mod_cast hy'eq
    have heqy : (1 / (3 ^ (k + 1) : ℝ)) * (y : ℝ) = (1 / 3 : ℝ) * (y' : ℝ) := by
      rw [hycast, pow_succ]
      have h3k0 : (3:ℝ) ^ k ≠ 0 := by positivity
      field_simp
    rw [heqy]
    exact_mod_cast hb1

/-- Helper: bridges the `ℕ`-valued `diffValuation3_case`/`sameValuation3_case` witnesses (stated
for `x y : ℕ`) back to the `ℤ`-valued runner speeds `u : Fin 2 → ℤ` used by `ML`, via
`Int.toNat`/`Int.toNat_of_nonneg` and the divisibility-to-valuation translations
`padicValNat_dvd_iff_le`/`padicValNat.eq_zero_of_not_dvd`. -/
theorem barajasSerra_card2_general (u : Fin 2 → ℤ) (hpos : ∀ i, 0 < u i) :
    (1 / 3 : ℝ) ≤ ML u := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  set x : ℕ := (u 0).toNat with hxdef
  set y : ℕ := (u 1).toNat with hydef
  have hx0 : 0 < x := Int.pos_iff_toNat_pos.mp (hpos 0)
  have hy0 : 0 < y := Int.pos_iff_toNat_pos.mp (hpos 1)
  have hxcast : (x : ℤ) = u 0 := Int.toNat_of_nonneg (hpos 0).le
  have hycast : (y : ℤ) = u 1 := Int.toNat_of_nonneg (hpos 1).le
  have key : ∃ t : ℝ, 0 < t ∧ (1/3:ℝ) ≤ nearestIntDist (t * x) ∧ (1/3:ℝ) ≤ nearestIntDist (t * y) := by
    by_cases hd : nu 3 x = nu 3 y
    · exact sameValuation3_case x y hx0 hy0 hd
    · exact diffValuation3_case x y hx0 hy0 hd
  obtain ⟨t, ht0, hbx, hby⟩ := key
  have hle : (1 / 3 : ℝ) ≤ gap u t := by
    apply le_gap
    intro i
    match i with
    | 0 => rw [← hxcast]; simpa [mul_comm] using hbx
    | 1 => rw [← hycast]; simpa [mul_comm] using hby
  calc (1/3:ℝ) ≤ gap u t := hle
    _ ≤ ML u := le_csSup (bddAbove_range_gap u) ⟨t, rfl⟩

theorem barajasSerra_card2 (u : Fin 2 → ℤ) (hpos : ∀ i, 0 < u i) :
    (1 / 3 : ℝ) ≤ ML u := by
  by_cases h0 : (3:ℤ) ∣ u 0
  · by_cases h1 : (3:ℤ) ∣ u 1
    · exact barajasSerra_card2_general u hpos
    · exact barajasSerra_card2_general u hpos
  · by_cases h1 : (3:ℤ) ∣ u 1
    · exact barajasSerra_card2_general u hpos
    · obtain ⟨hb0, hb1⟩ := coprime3_case (u 0) (u 1) h0 h1
      have hle : (1 / 3 : ℝ) ≤ gap u (1/3) := by
        apply le_gap
        intro i
        fin_cases i
        · simpa [mul_comm] using hb0
        · simpa [mul_comm] using hb1
      calc (1/3:ℝ) ≤ gap u (1/3) := hle
        _ ≤ ML u := le_csSup (bddAbove_range_gap u) ⟨(1/3:ℝ), rfl⟩

theorem barajasSerra_card4_easy (D : Finset ℕ) (hDne : D.Nonempty) (hpos : ∀ d ∈ D, 0 < d)
    (m : ℕ) (hm : m = D.sup (nu 5)) (hcard : ∀ j < m, (Dlevel 5 D j).card ≤ 2) :
    ∃ t : ℝ, 0 < t ∧ ∀ d ∈ D, (1 / 5 : ℝ) ≤ nearestIntDist (t * d) := by
  apply primeFilteringCor3Top 5 (by decide) D hDne hpos m hm
  intro j hj
  have := hcard j hj
  omega

theorem card4_hard_rotation_normalize
    (r1 r2 r3 : ℕ) (h1 : r1 < 5) (h2 : r2 < 5) (h3 : r3 < 5)
    (hne12 : r1 ≠ r2) (hne13 : r1 ≠ r3) (hne23 : r2 ≠ r3)
    (hhard : ¬ ∃ k < 5, ({(r1 + k) % 5, (r2 + k) % 5, (r3 + k) % 5} : Finset ℕ) ⊆
      ({0, 1, 2} : Finset ℕ)) :
    ∃ k < 5, ({(r1 + k) % 5, (r2 + k) % 5, (r3 + k) % 5} : Finset ℕ) = ({0, 2, 3} : Finset ℕ) := by
  interval_cases r1 <;> interval_cases r2 <;> interval_cases r3 <;>
    first
      | (exfalso; omega)
      | (exfalso; apply hhard; decide)
      | decide

theorem card4_window_easy (r1 r2 r3 : ℕ) (h1 : r1 < 5) (h2 : r2 < 5) (h3 : r3 < 5)
    (hnd : r1 = r2 ∨ r1 = r3 ∨ r2 = r3) :
    ∃ k < 5, ({(r1 + k) % 5, (r2 + k) % 5, (r3 + k) % 5} : Finset ℕ) ⊆ ({0, 1, 2} : Finset ℕ) := by
  interval_cases r1 <;> interval_cases r2 <;> interval_cases r3 <;>
    first
      | (exfalso; omega)
      | decide

theorem card4_window_dichotomy (r1 r2 r3 : ℕ) (h1 : r1 < 5) (h2 : r2 < 5) (h3 : r3 < 5) :
    (∃ k < 5, ({(r1 + k) % 5, (r2 + k) % 5, (r3 + k) % 5} : Finset ℕ) ⊆ ({0, 1, 2} : Finset ℕ)) ∨
    (r1 ≠ r2 ∧ r1 ≠ r3 ∧ r2 ≠ r3 ∧
      ∃ k < 5, ({(r1 + k) % 5, (r2 + k) % 5, (r3 + k) % 5} : Finset ℕ) = ({0, 2, 3} : Finset ℕ)) := by
  by_cases hnd : r1 = r2 ∨ r1 = r3 ∨ r2 = r3
  · exact Or.inl (card4_window_easy r1 r2 r3 h1 h2 h3 hnd)
  · push_neg at hnd
    obtain ⟨hne12, hne13, hne23⟩ := hnd
    by_cases hhard : ∃ k < 5, ({(r1 + k) % 5, (r2 + k) % 5, (r3 + k) % 5} : Finset ℕ) ⊆
        ({0, 1, 2} : Finset ℕ)
    · exact Or.inl hhard
    · exact Or.inr ⟨hne12, hne13, hne23,
        card4_hard_rotation_normalize r1 r2 r3 h1 h2 h3 hne12 hne13 hne23 hhard⟩

theorem card4_rotation_is_multiplication (p m k s : ℕ) (hp : p.Prime) (hk : k < p)
    (d1 d2 d3 : ℕ) (hv1 : nu p d1 = 0) (hv2 : nu p d2 = 0) (hv3 : nu p d3 = 0)
    (hs1 : rp p d1 = s) (hs2 : rp p d2 = s) (hs3 : rp p d3 = s) :
    qarc p m (p ^ (m + 1)) ((1 + p ^ m * k) * d1) = (qarc p m (p ^ (m + 1)) d1 + k * s) % p ∧
    qarc p m (p ^ (m + 1)) ((1 + p ^ m * k) * d2) = (qarc p m (p ^ (m + 1)) d2 + k * s) % p ∧
    qarc p m (p ^ (m + 1)) ((1 + p ^ m * k) * d3) = (qarc p m (p ^ (m + 1)) d3 + k * s) % p := by
  have hm0 : m - 0 = m := by omega
  refine ⟨?_, ?_, ?_⟩
  · have := qarc_mul_lam_eq p 0 m hp (by omega) k hk d1 hv1
    rwa [hm0, hs1] at this
  · have := qarc_mul_lam_eq p 0 m hp (by omega) k hk d2 hv2
    rwa [hm0, hs2] at this
  · have := qarc_mul_lam_eq p 0 m hp (by omega) k hk d3 hv3
    rwa [hm0, hs3] at this

theorem case_as2_minority (s other q1 q2 qd3 : ℕ)
    (hs : s = 1 ∨ s = 2)
    (hother : other = (2 * s) % 5 ∨ other = (5 - (2 * s) % 5) % 5)
    (hq1 : q1 = 1 ∨ q1 = 2) (hq2 : q2 = 1 ∨ q2 = 2) (hqd3 : qd3 < 5) :
    ∃ k < 5, ((q1 + k * s) % 5 ≠ 0 ∧ (q1 + k * s) % 5 ≠ 4) ∧
      ((q2 + k * s) % 5 ≠ 0 ∧ (q2 + k * s) % 5 ≠ 4) ∧
      ((qd3 + k * other) % 5 ≠ 0 ∧ (qd3 + k * other) % 5 ≠ 4) := by
  rcases hs with rfl | rfl <;> rcases hother with rfl | rfl <;>
    rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl <;>
    interval_cases qd3 <;> decide

end LRSpectrumFull.BarajasSerra
