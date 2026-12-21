import ACSP.AdelicCompact
import ACSP.FullAlmostEverywhere

/-!
# Inclusions of restricted products

The component maps have compact preimages of compact sets. Away from
finitely many primes they preserve and reflect integrality. A compact
set in the target lies in a box which is integral at almost every prime,
so its preimage is compact as well.
-/
namespace ACSP.LocalGroups
open Filter Topology RestrictedProduct
noncomputable section
variable {ι : Type} {M N : LocalGroups ι}

structure Inclusion (M N : LocalGroups ι) where
  b : ∀ v, M.G v →* N.G v
  ct : ∀ v, Continuous (b v)
  inj : ∀ v, Function.Injective (b v)
  cp : ∀ v (K : Set (N.G v)), IsCompact K → IsCompact ((b v) ⁻¹' K)
  standard : ∀ᶠ v in cofinite, ∀ g, g ∈ M.K v ↔ b v g ∈ N.K v

namespace Inclusion
variable (e : Inclusion M N)

theorem integral : ∀ᶠ v in cofinite, Set.MapsTo (e.b v) (M.K v) (N.K v) :=
  e.standard.mono fun _ h g => (h g).mp

def hom : M.H →* N.H :=
  mapAlongMonoidHom M.G N.G (B₁ := M.K) (B₂ := N.K) id tendsto_id e.b e.integral

theorem continuous : Continuous e.hom :=
  mapAlong_continuous M.G N.G
    (A₁ := fun v => (M.K v : Set (M.G v))) (A₂ := fun v => (N.K v : Set (N.G v)))
    (𝓕₁ := cofinite) (𝓕₂ := cofinite) id tendsto_id (fun v => e.b v) e.integral e.ct

theorem injective : Function.Injective e.hom := by
  intro x y h
  apply RestrictedProduct.ext
  intro v
  exact e.inj v (congrArg (fun z : N.H => z v) h)

theorem compact (K : Set N.H) (h : IsCompact K) : IsCompact (e.hom ⁻¹' K) := by
  let D := fun v => (e.b v) ⁻¹' ((N.factor v).proj '' K)
  have cp : ∀ v, IsCompact (D v) := fun v => e.cp v _ (h.image (N.projection v))
  have good : ∀ᶠ v in cofinite, D v ⊆ M.K v := by
    filter_upwards [e.standard,N.compact_integral h] with v eq sub
    rintro g ⟨x,hx,a⟩
    exact (eq g).mpr (a ▸ sub x hx)
  refine (M.compact_box D cp good).of_isClosed_subset (h.isClosed.preimage e.continuous) ?_
  intro x hx v
  exact ⟨e.hom x,hx,rfl⟩

theorem single (v : ι) (x : M.G v) :
    e.hom ((M.factor v).incl x) = (N.factor v).incl (e.b v x) := by
  apply RestrictedProduct.ext
  intro w
  change e.b w ((M.factor w).proj ((M.factor v).incl x)) =
    (N.factor w).proj ((N.factor v).incl (e.b v x))
  by_cases h : w = v
  · subst w
    rw [(M.factor v).left,(N.factor v).left]
  rw [M.disjoint h,N.disjoint h,map_one]

end Inclusion
end
end ACSP.LocalGroups
