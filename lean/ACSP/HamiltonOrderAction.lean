import ACSP.HamiltonOrderLevel
import ACSP.HamiltonAutomorphisms
/-!
# The arithmetic subgroup acts by automorphisms, integrally at every prime

For the larger rational subgroup, clearing an odd denominator on
the Tate modules gives an actual endomorphism. The compact level
consists of automorphisms congruent to the identity on every test
algebra.
-/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton Module Topology
open NumberField IsDedekindDomain Filter Inversion.Integrality
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

variable {F D I J : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {B : QuaternionModel F D} {d : I → Fˣ}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "L" => FiniteIsometries.groups B d
local notation "δ" => FiniteIsometries.diagonal B d
local notation "Mat" => Matrix (I × J) (I × J) Rational
local notation "G" => Form.group (hermitian d B)
open Inversion
variable {W : Type} [Ring W]

structure OddTateTests (S : Choices B d) (ρ : G →* W) (O : Subring W)
    extends OddTests O where
  tate : ∀ (g : G) (a : OddIndex), S.Clears ((δ) g) a →
    ∀ p : ℕ, p.Prime → Odd p → a.n • ρ g ∈ localAt p

variable {S : Choices B d} {ρ : (B.hermitian d).group →* W} {O : Subring W} {c : ℕ}
    (T : OddTateTests S ρ O) (h : SmallLevel S ρ O c)

namespace OddTateTests
include T in
theorem cleared (g : domain O ρ) (a : OddIndex) (clear : S.Clears ((δ) g.val)⁻¹ a) :
    a.n • ρ g.val⁻¹ ∈ O := by
  rw [← map_inv] at clear
  exact T.endomorphism ((aboveTwo O).toAddSubgroup.nsmul_mem g.property.2 _)
    (T.tate _ _ clear)

include h T in
theorem congruent (g : G) (ok : (δ) g ∈ S.box.level) :
    ∃ u ∈ O, (2^c : ℕ) • u = ρ g - 1 := by
  apply T.congruence (h g (Choices.box_two g ok))
  simpa only [OddIndex.n_one,one_smul] using T.tate g 1 (Choices.box_clears g ok)

include h T in
theorem integral (g : G) (ok : (δ) g ∈ S.box.level) : ρ g ∈ O := by
  obtain ⟨u,hu,e⟩ := T.congruent h g ok
  have k : ρ g - 1 ∈ O := e ▸ O.toAddSubgroup.nsmul_mem hu _
  simpa using O.add_mem k O.one_mem

local notation "Δ" => Arithmetic.lattice δ (LocalGroups.Box.level (Choices.box S))

def action (T : OddTateTests S ρ O) (h : SmallLevel S ρ O c) : Δ →* O where
  toFun g := ⟨ρ g.val,T.integral h _ g.property⟩
  map_one' := Subtype.ext (map_one ρ)
  map_mul' g k := Subtype.ext (map_mul ρ g.val k.val)

def units (T : OddTateTests S ρ O) (h : SmallLevel S ρ O c) : Δ →* Oˣ :=
  (T.action h).toHomUnits

theorem units_apply (g : Δ) : (T.units h g).val.val = ρ g.val := rfl

theorem level (g : Δ) : ∃ u : O, (T.units h g).val = 1 + (2^c : ℕ) • u := by
  obtain ⟨u,hu,e⟩ := T.congruent h _ g.property
  refine ⟨⟨u,hu⟩,Subtype.ext ?_⟩
  change ρ g.val = 1 + (2^c : ℕ) • u
  rw [e,add_comm,sub_add_cancel]

theorem fixes {X : Type} [AddCommGroup X] (ev : O →+* AddMonoid.End X)
    (g : Δ) (x : X) (kill : (2^c : ℕ) • x = 0) : ev (T.units h g).val x = x := by
  obtain ⟨u,e⟩ := T.level h g
  apply ThetaExtension.fixes_kernel c _ _ kill
  exact ⟨ev u,by rw [e,map_add,map_one,map_nsmul]⟩

end OddTateTests
end
end ACSP.Arithmetic.HamiltonSplit
