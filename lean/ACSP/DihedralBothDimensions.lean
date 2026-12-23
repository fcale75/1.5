import ACSP.DihedralProductModel
import ACSP.DihedralBundleTrace

/-! # Nonvanishing and dimension before and after the isogeny -/
namespace ACSP.Hermitian.Orders.AuxiliaryOrder
open Matrix Inversion Arithmetic.Dihedral Form.UnitPair.Frame Module
noncomputable section
variable {D V C k : Type} [DivisionRing D] [StarRing D] [CharZero D]
    [AddCommGroup V] [Module Dᵐᵒᵖ V] {H : Form Dᵐᵒᵖ V} {P : H.UnitPair} {m : ℕ}
    {r : ℕ} (A : AuxiliaryOrder D r) (F : P.Frame m)
    [Field k] [AddCommGroup C]
    {B : PicardAction (inclusion A.S) (Fin 3 ⊕ Fin m) C} (R : EllipticRows B)
    (U W : PullbackSpaces B k)
local notation "J" => Fin 3 ⊕ Fin m
local notation "ι" => inclusion A.S
local notation "Δ" => F.levelTwo (ι)
local notation "mat" => F.integralRep (ι)
local notation "β" => Matrix.scalar (Fin 3 ⊕ Fin m) A.b
local notation "L" => R.bundle
local notation "Lₚ" => A.p • R.bundle

open Inversion.ProjectivePair.Cech
variable [Fact r.Prime] [CharP k r] [IsAlgClosed k]
    {d : AbelianInvariants k} (law : AbelianLaws d)
    (G : ProductModel R U d) (D₀ : DivisorRestriction k (U.space R.bundle) k)
    {Q : SquarePullback k} (T : CurveRestriction A R U D₀ Q)

include D₀ in
omit [Fact r.Prime] [CharP k r] [IsAlgClosed k] [CharZero D] in
theorem first_nontrivial : Nontrivial (U.space R.bundle) :=
  D₀.restrict_bijective.2.nontrivial

include D₀ G law in
omit [Fact r.Prime] [CharP k r] [CharZero D] in
theorem first_dimension :
    FiniteDimensional k (U.space L) ∧ finrank k (U.space L) = 1 := by
  have : Nontrivial (U.space ((1:ℕ) • R.bundle)) := by
    rw [one_nsmul]
    exact A.first_nontrivial R U D₀
  let P₁ := fun b => FiniteDimensional k (U.space b) ∧ finrank k (U.space b) = 1
  have h := G.dimension law 1 (by decide)
  rw [one_pow] at h
  exact (congrArg P₁ (one_nsmul R.bundle)).mp h

include T G law in
theorem power_dimension :
    FiniteDimensional k (U.space (Lₚ)) ∧ finrank k (U.space (Lₚ)) = A.p ^ (3+m) := by
  have := A.first_nontrivial R U D₀
  have := (A.beta_injective R U T).nontrivial
  exact G.dimension law A.p A.prime.pos


end
end ACSP.Hermitian.Orders.AuxiliaryOrder
