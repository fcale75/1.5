import ACSP.OddDiagonalIntegers
import ACSP.SplitObstruction

/-! # Excluding a finite flat model by an odd product of conjugate units -/
namespace ACSP.TwoLines
open Matrix
open scoped Matrix Classical
noncomputable section
variable {W G Y k R Ω : Type} [Group W] [Group G] [Group Y] [Field k]
    [CommRing R] [Field Ω] [Algebra R Ω]
    {τ : W →* (Ω ≃ₐ[R] Ω)} {ρ : G →* GL (Fin 2) k} {ε : Quadratic G} {j : W →* G} {w : W}

variable [CharP k 2] [TopologicalSpace G] {B : GL (Fin 2) k}

open IntegralPoints
variable {A S : Type} [CommRing A] [Algebra R A] [Module.Finite R A]
    [CommRing S] [Algebra R S]


variable [IsDomain R] [IsDiscreteValuationRing R] [TopologicalSpace W]

omit [TopologicalSpace W] [TopologicalSpace G] in
theorem QuadraticData.interchange (D : QuadraticData S τ ε j) :
    ∃ g, ε (j g) ≠ 1 := by
  by_contra! fix
  have int : IsIntegral R D.t :=
    IsIntegral.of_pow (n := 2) (by decide) (by rw [D.root]; exact isIntegral_algebraMap)
  obtain ⟨b,h⟩ := D.rational _ int (fun g => (D.character g).mp (fix g))
  apply IntegralPoints.odd_square D.odd (isUnit_one : IsUnit (1:R)) (b := b)
  apply D.base
  rw [map_pow,h,D.root,mul_one]

theorem Sign.no_flat_by_product (s : Sign (basisChange ρ B) ε)
    (det : ∀ g, (ρ g).val.det = 1) (fin : Finite ρ.range)
    (lc : IsLocallyConstant ρ) (ct : Continuous j)
    (rings : IntegerRings τ) (D : QuadraticData S τ ε j)
    (C : Coordinates A τ ρ j) : False := by
  obtain ⟨w,hw⟩ := D.interchange
  have op : IsOpen ((ρ.comp j).ker : Set W) := (lc.comp_continuous ct).isOpen_fiber 1
  obtain ⟨T,_,_,_,_,ι,inj,int,fix⟩ := rings _ op
  have nz : ρ (j w) ≠ 1 := fun e => hw (s.unramified (MonoidHom.mem_ker.mpr e))
  obtain ⟨U⟩ := C.unit (s.involution det hw) nz ι inj int fix
  let L := rotations (ρ.comp j) (ε.comp j)
  have : Finite L := finite_rotations fin
  let _ : Fintype (rotations (ρ.comp j) (ε.comp j)) := Fintype.ofFinite L
  exact U.obstruction (ε.comp j) s.odd_rotations hw D.base D.rational D.a D.odd D.t D.root D.character

theorem Unbounded.split_by_product {N : Subgroup G} {Z : Type} [Group Z]
    {loc : Z →* G} {wild : Subgroup Z} (D : QuadraticData S τ ε j)
    (ct : Continuous j) (rings : IntegerRings τ) :
    ¬ Unbounded ε N loc wild (HasModel (k := k) τ j) := by
  intro many
  obtain ⟨ρ,⟨F⟩,⟨L⟩⟩ := many 1
  let _ := F.ring
  let _ := F.algebra
  let _ := F.finite
  exact L.sign.no_flat_by_product L.det L.finite L.lc ct rings D F.coordinates

end
end ACSP.TwoLines
