import ACSP.LineAtlasPull
namespace ACSP.Polarization.Euler
open AlgebraicGeometry CategoryTheory Inversion Inversion.ProjectivePair.Cech LocalFrameMap
noncomputable section
set_option maxHeartbeats 2400000
variable {X Y : Scheme.{0}} {M N L : X.Modules} {U : X.Opens}

theorem same_open (x : Γ(M,U)) : LocalFrameMap.res M le_rfl x = x := by
  change M.presheaf.map (𝟙 (.op U)) x = x
  rw [M.presheaf.map_id]
  rfl

theorem atlas_mul {ι : Type} {W : ι → X.Opens}
    (A : LineAtlas M W) (B : LineAtlas N W) (C : LineAtlas L W)
    (cov : LineAtlas.Covers W) (p : LineAtlas.Multiply A B C) (i : ι) :
    (LineAtlas.pairing A B C cov p).mul _ (A.e i) (B.e i) = C.e i := by
  have h := LineAtlas.mul_eq A B C p cov (A.e i) (B.e i) le_rfl (i := i) le_rfl
  have a := A.read_smul (i := i) le_rfl 1
  have b := B.read_smul (i := i) le_rfl 1
  rw [one_smul] at a b
  rw [same_open] at h
  change LineAtlas.mul A B C cov p (A.e i) (B.e i) = _
  rw [h]
  change (A.coord (i := i) le_rfl (A.vector (i := i) le_rfl) *
    B.coord (i := i) le_rfl (B.vector (i := i) le_rfl)) • C.vector (i := i) le_rfl = _
  rw [a,b,mul_one,one_smul]
  exact same_open _

theorem pull_product (f : Y ⟶ X) (S : TensorPairing M N L)
    (l : locallyFreeOne M) (m : locallyFreeOne N)
    {e : Γ(M,U)} {u : Γ(N,U)} (he : FrameOn M U e) (hu : FrameOn N U u) :
    ∃ T : TensorPairing ((Scheme.Modules.pullback f).obj M)
      ((Scheme.Modules.pullback f).obj N) ((Scheme.Modules.pullback f).obj L),
      T.mul _ (pullSection f M U e) (pullSection f N U u) = pullSection f L U (S.mul _ e u) := by
  obtain ⟨V,c,⟨A⟩,⟨B⟩⟩ := LineAtlas.common l m
  let W : Option X → X.Opens := fun i => Option.elim i U V
  let R : LineAtlas M W := ⟨fun | none => e | some i => A.e i,
    fun | none => he | some i => A.basis i⟩
  let Q : LineAtlas N W := ⟨fun | none => u | some i => B.e i,
    fun | none => hu | some i => B.basis i⟩
  have cov : LineAtlas.Covers (fun i => f ⁻¹ᵁ W i) := by
    intro y
    obtain ⟨i,hi⟩ := c (f y)
    exact ⟨some i,hi⟩
  exact ⟨_,atlas_mul (R.inverse f) (Q.inverse f) ((R.product Q S).inverse f)
    cov (LineAtlas.Multiply.inverse f (R.product_ratio Q S)) none⟩

end
end ACSP.Polarization.Euler
