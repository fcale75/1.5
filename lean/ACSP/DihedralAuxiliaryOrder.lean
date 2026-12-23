import ACSP.DihedralMaximalOrder

/-! # The auxiliary prime and maximal order for the reflection construction -/
namespace ACSP.Hermitian.Orders
open Module Submodule
noncomputable section
variable {D : Type} [DivisionRing D] [StarRing D] [Algebra ℚ D]

open Form.UnitPair.Frame NumberField IsDedekindDomain
variable {r : ℕ}

def inclusion (S : StarSubalgebra ℤ D) : OrderEmbedding S D where
  inc := S.toSubalgebra.val.toRingHom
  inj := Subtype.val_injective
  conj _ := rfl

structure AuxiliaryOrder (D : Type) [DivisionRing D] [StarRing D] (r : ℕ) where
  S : StarSubalgebra ℤ D
  maximal : MaximalOrder S.toSubalgebra
  p : ℕ
  n : ℕ
  prime : p.Prime
  large : 3 < p
  above : r < p
  pos : 0 < n
  eq : p = 1 + 4*n
  nonsquare : ¬ IsSquare (1 - (p : ZMod r))
  u : S
  pure : star (u : D) = -(u : D)
  square : (u : D) * (u : D) = -(n : D)

variable [Fact r.Prime] [Fact (2 < r)] (B : QuaternionModel ℚ D)

theorem auxiliary_order (hd : B.definite)
    (ram : ∀ v : HeightOneSpectrum (𝓞 ℚ), B.divisionAt v → (r : 𝓞 ℚ) ∈ v.asIdeal)
    (bound : ℕ) : ∃ A : AuxiliaryOrder D r, bound < A.p := by
  obtain ⟨p,n,u,hb,gt,hr,hp,pos,eq,ns,pure,sq⟩ :=
    LocalQuaternion.auxiliary_element B hd ram bound
  obtain ⟨T,ht,hu⟩ := maximal_containing B sq
  let S : StarSubalgebra ℤ D := ⟨T,fun hx => conjugate_mem B T ht.1.1 hx⟩
  exact ⟨⟨S,ht,p,n,hp,gt,hr,pos,eq,ns,⟨u,hu⟩,pure,sq⟩,hb⟩

end
end ACSP.Hermitian.Orders
