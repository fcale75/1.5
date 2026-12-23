import ACSP.DepthDimension

/-! # Additivity of principal fixed dimensions

The averaging property is stated for the ambient module alone. In
particular it preserves the subspace on which the map is equivariant.
-/
namespace ACSP.Sp.Parameter.Depth
open Matrix Weil
open scoped Matrix
noncomputable section
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
    {O : Subring P} {c s : Pˣ} {t : P}
open Module
variable {k V Z : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup Z] [Module k Z]
    {ρ : GroupSp I P →* V ≃ₗ[k] V} {σ : GroupSp I P →* Z ≃ₗ[k] Z}
    {U : Submodule k V} {π : Pˣ}

def Average (O : Subring P) (π : Pˣ) (ρ : GroupSp I P →* V ≃ₗ[k] V) : Prop :=
  ∀ j : ℕ, 0 < j → ∀ x : V, ∃ y ∈ fixedSpace O (π.val^j) ρ,
    ∀ S : Submodule k V, (∀ g, Principal O (π.val^j) g → ρ g x - x ∈ S) → y-x ∈ S

def Respects (ρ : GroupSp I P →* V ≃ₗ[k] V) (σ : GroupSp I P →* Z ≃ₗ[k] Z)
    (U : Submodule k V) (T : V →ₗ[k] Z) : Prop :=
  ∀ g, ∀ x ∈ U, T (ρ g x) = σ g (T x)

variable {T : V →ₗ[k] Z} (st : Stable ρ U) (eq : Respects ρ σ U T)
include st eq

theorem Respects.stable : Stable σ (U.map T) := by
  rintro g _ ⟨x,hx,rfl⟩
  exact ⟨_,st g x hx,eq g x hx⟩

theorem Respects.kernel : Stable ρ (U ⊓ T.ker) := by
  rintro g x ⟨hx,h⟩
  exact ⟨st g x hx,LinearMap.mem_ker.mpr (by rw [eq g x hx,LinearMap.mem_ker.mp h,map_zero])⟩

variable (avg : Average O π ρ)
include avg

theorem Respects.image {j : ℕ} (pos : 0 < j) :
    (U ⊓ fixedSpace O (π.val^j) ρ).map T =
      U.map T ⊓ fixedSpace O (π.val^j) σ := by
  ext z
  constructor
  · rintro ⟨x,⟨hx,fix⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,fun g hg => (eq g x hx).symm.trans (congrArg T (fix g hg))⟩
  rintro ⟨⟨x,hx,rfl⟩,fix⟩
  obtain ⟨y,hy,e⟩ := avg j pos x
  have mem := e U (fun g _ => U.sub_mem (st g x hx) hx)
  have ker := e T.ker (fun g hg => LinearMap.mem_ker.mpr
    (by rw [map_sub,eq g x hx,fix g hg,sub_self]))
  exact ⟨y,⟨(sub_add_cancel y x) ▸ U.add_mem mem hx,hy⟩,
    sub_eq_zero.mp ((map_sub T y x).symm.trans (LinearMap.mem_ker.mp ker))⟩

theorem Respects.count {j : ℕ} (pos : 0 < j)
    (fin : FiniteDimensional k (fixedSpace O (π.val^j) ρ)) :
    finrank k (U ⊓ fixedSpace O (π.val^j) ρ : Submodule k V) =
      finrank k (U.map T ⊓ fixedSpace O (π.val^j) σ : Submodule k Z) +
      finrank k ((U ⊓ T.ker) ⊓ fixedSpace O (π.val^j) ρ : Submodule k V) := by
  let H := U ⊓ fixedSpace O (π.val^j) ρ
  have : FiniteDimensional k H := Submodule.finiteDimensional_of_le inf_le_right
  have r := (T.domRestrict H).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,← Submodule.finrank_map_subtype_eq H,
    LinearMap.ker_domRestrict,Submodule.map_comap_subtype] at r
  rw [← Respects.image st eq avg pos,inf_right_comm U T.ker]
  exact r.symm

end
end ACSP.Sp.Parameter.Depth
