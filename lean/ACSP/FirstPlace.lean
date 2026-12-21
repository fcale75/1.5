import ACSP.CommonBall
import ACSP.WeilInput

/-!
# The first auxiliary prime, independently of ramification

Once the unitary argument rules out simultaneous rank at least two,
a nonzero character modulo the invariants forces coefficient
characteristic two. This step uses only the four-variable symplectic
group for the slice and works before choosing any further place.
-/
namespace ACSP.Sp.Line
open Filter Topology OddDivision Detection Kernel Picard
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {G A : Type} [Group G] [TopologicalSpace G] [Group A]
    [TopologicalSpace A] [IsTopologicalGroup A] {p : A →* G}
    {ℓ : ℕ} [Fact ℓ.Prime]

structure FirstPlace (p : A →* G) (ℓ : ℕ) [Fact ℓ.Prime] where
  t : ℕ
  [prime : Fact t.Prime]
  ne : ℓ ≠ t
  I : Type
  [fin : Fintype I]
  D : I → Factor (GroupSp (Fin 3) ℚ_[t]) G
  apart : ∀ i j, i ≠ j → ∀ h, (D i).proj ((D j).incl h) = 1
  ct : ∀ i, Continuous (D i).incl
  cd : ∀ i, Continuous (D i).part
  central : ∀ i, Centrality p.ker p (D i).incl.range
  d : Parameters (Coeff ℓ) t
  weil : WeilInput ℓ d

attribute [instance] FirstPlace.prime FirstPlace.fin

namespace FirstPlace
variable (a : FirstPlace p ℓ)

def factors : Factors ℚ_[a.t] G a.I where
  j i := (a.D i).incl
  inj i := (a.D i).injective
  apart i j h x y := (a.D i).apart x _ (a.apart i j h y)
  split i g := by
    let l := a.D i
    refine ⟨g * (l.incl (l.proj g))⁻¹,l.proj g,inv_mul_cancel_right _ _ |>.symm,fun h => ?_⟩
    apply Commute.symm
    apply l.apart
    rw [map_mul,map_inv,l.left,mul_inv_cancel]

omit [IsTopologicalGroup A] in
theorem nonzero : (a.t : Coeff ℓ) ≠ 0 :=
  CharP.cast_ne_zero_of_ne_of_prime (Coeff ℓ) (Fact.out : a.t.Prime) a.ne

def Excludes (onto : Function.Surjective p) : Prop :=
  let _ := a.d.D.compact
  Shear.Exclusion (adelic (Coeff ℓ) onto (ker_inner p))
    (a.factors.coordinates a.d.D.add (integral_units a.d.D.O a.t (padic_lim a.t)))

theorem fixed (onto : Function.Surjective p) (l : a.I) (x : X A p.ker (Coeff ℓ))
    (h : ∀ g, adelic (Coeff ℓ) onto (ker_inner p) ((a.D l).incl g) x = x) : x = 0 := by
  have : Group.IsPerfect (GroupSp (Fin 3) ℚ_[a.t]) := Sp.perfect
  exact (a.D l).no_fixed onto (a.central l) x h

variable [CompactSpace p.ker]

set_option maxHeartbeats 520000 in
theorem characteristic (onto : Function.Surjective p) (op : IsOpenMap p) (ex : a.Excludes onto)
    {x : X A p.ker (Coeff ℓ)} (nx : x ≠ 0) : ℓ = 2 := by
  let ρ := adelic (Coeff ℓ) onto (ker_inner p)
  let _ := a.d.D.compact
  have sm (l : a.I) (y : X A p.ker (Coeff ℓ)) :
      IsLocallyConstant (fun g => ρ (a.factors.j l g) y) :=
    (smooth_adelic onto op (ker_inner p) y).comp_continuous (a.ct l)
  obtain ⟨l,M,nz,stable,rank⟩ := a.factors.choose ρ a.d.D.add a.t (padic_nz a.t)
    a.nonzero (padic_lim a.t) (integral_compact a.d.D.O)
    (integral_units a.d.D.O a.t (padic_lim a.t)) a.d.D.lc sm ex x nx
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  have R := of_rank_bound a.d.D ((Shear.restrict ρ M stable).comp (a.factors.j l)) a.t
    a.nonzero (padic_lim a.t) (smooth_restriction stable _ (sm l)) rank
  exact a.weil.models.force _ R (fixed_restriction stable _ (a.fixed onto l)) ⟨v,hv⟩
    (fun h => nv (congrArg Subtype.val h))

end FirstPlace
end
end ACSP.Sp.Line
