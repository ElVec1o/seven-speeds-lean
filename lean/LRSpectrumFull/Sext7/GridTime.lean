import LRSpectrumFull.Sext6.PairAgree
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Nat.Prime.Int

/-
# Sext7.GridTime: one CRT time realising every grid point

For a prime `p`, a modulus `q` coprime to `p`, a unit `u` mod `p` and a grid point `(k, t)` (`k < q`, `t < p`),
there is an integer `Mt` such that every speed `w` with `w = u x (mod p)` and `w = c (mod q)` satisfies
`w * Mt = q x t + p c k (mod q p)`.  (`Mt = u^-1 q t (mod p)`, `Mt = p k (mod q)`.)
The right-hand side is exactly the integer behind the table bit `wExp p q x c k t` of `K7B.ChkB`.
-/
namespace LRSpectrumFull
namespace Sext7
open Sext6

theorem grid_time (p q : ℕ) (hp : p.Prime) (hq : 0 < q) (hpq : Nat.Coprime p q) (u : ℤ)
    (hu : ¬ (p : ℤ) ∣ u) (k t : ℕ) :
    ∃ Mt : ℤ, ∀ w x c : ℤ, (p : ℤ) ∣ w - u * x → (q : ℤ) ∣ w - c →
      ((q * p : ℕ) : ℤ) ∣ w * Mt - ((q : ℤ) * x * (t : ℤ) + (p : ℤ) * c * (k : ℤ)) := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hcu : IsCoprime (p : ℤ) u := hpz.coprime_iff_not_dvd.2 hu
  obtain ⟨a, ub, hab⟩ := hcu
  have hu1 : (p : ℤ) ∣ u * ub - 1 := ⟨-a, by linear_combination hab⟩
  have hcop : IsCoprime (p : ℤ) (q : ℤ) := by exact_mod_cast Nat.isCoprime_iff_coprime.2 hpq
  obtain ⟨Mt, h1, h2⟩ := crt_two (p : ℤ) (q : ℤ) hcop (ub * ((q : ℤ) * (t : ℤ))) ((p : ℤ) * (k : ℤ))
  refine ⟨Mt, fun w x c hwx hwc => ?_⟩
  have hdp : (p : ℤ) ∣ w * Mt - ((q : ℤ) * x * (t : ℤ) + (p : ℤ) * c * (k : ℤ)) := by
    have h := dvd_part (p : ℤ) w u ub x ((q : ℤ) * (t : ℤ)) Mt ((p : ℤ) * c * (k : ℤ)) hwx hu1 h1
      ⟨c * (k : ℤ), by ring⟩
    have e : w * Mt - ((q : ℤ) * x * (t : ℤ) + (p : ℤ) * c * (k : ℤ)) =
        w * Mt - x * ((q : ℤ) * (t : ℤ)) - (p : ℤ) * c * (k : ℤ) := by ring
    rw [e]; exact h
  have hdq : (q : ℤ) ∣ w * Mt - ((q : ℤ) * x * (t : ℤ) + (p : ℤ) * c * (k : ℤ)) := by
    obtain ⟨a1, ha1⟩ := h2
    obtain ⟨a2, ha2⟩ := hwc
    exact ⟨w * a1 + (p : ℤ) * (k : ℤ) * a2 - x * (t : ℤ), by linear_combination w * ha1 + (p : ℤ) * (k : ℤ) * ha2⟩
  have h := hcop.mul_dvd hdp hdq
  have e : ((q * p : ℕ) : ℤ) = (p : ℤ) * (q : ℤ) := by push_cast; ring
  rw [e]; exact h

end Sext7
end LRSpectrumFull
