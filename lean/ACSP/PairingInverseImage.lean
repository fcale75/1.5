import ACSP.PairingAcross

namespace ACSP.Inversion.ProjectivePair.Cech.TensorPairing
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap
noncomputable section
set_option maxHeartbeats 1800000
variable {X : Scheme.{0}} {M N L M' N' L' M'' N'' L'' : X.Modules}
  {U V : X.Opens}
variable {Y Z : Scheme.{0}} {A B C : Y.Modules} {P Q R : Z.Modules}
    {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X}
    {T : TensorPairing M N L} {S : TensorPairing A B C} {D : TensorPairing P Q R}
    {i : (pullback f).obj M ≅ A} {j : (pullback f).obj N ≅ B}
    {k : (pullback f).obj L ≅ C}

theorem atlas_mul {ι : Type} {W : ι → X.Opens}
    (a : LineAtlas M W) (b : LineAtlas N W) (c : LineAtlas L W)
    (cov : LineAtlas.Covers W) (p : LineAtlas.Multiply a b c)
    {v : ι} (e : V ≤ W v) :
    (a.pairing b c cov p).mul V (a.vector e) (b.vector e) = c.vector e := by
  have u := LineAtlas.mul_eq a b c p cov (a.vector e) (b.vector e) le_rfl e
  rw [LineAtlas.restrict_id,LineAtlas.restrict_id,LineAtlas.restrict_id] at u
  have one (M : X.Modules) (d : LineAtlas M W) : d.coord e (d.vector e) = 1 := by
    simpa only [one_smul] using d.read_smul e 1
  rw [LineAtlas.localProduct,one,one,mul_one,one_smul] at u
  exact u

theorem inverse_exists (T : TensorPairing M N L) (l : locallyFreeOne M)
    (m : locallyFreeOne N) (f : Y ⟶ X) :
    ∃ S : TensorPairing ((pullback f).obj M) ((pullback f).obj N) ((pullback f).obj L),
      T.Across S (Iso.refl _) (Iso.refl _) (Iso.refl _) := by
  obtain ⟨W,cov,⟨a⟩,⟨b⟩⟩ := LineAtlas.common l m
  let c := a.product b T
  have p : LineAtlas.Multiply (a.inverse f) (b.inverse f) (c.inverse f) := LineAtlas.Multiply.inverse f (a.product_ratio b T)
  have cov' : LineAtlas.Covers (fun i => f ⁻¹ᵁ W i) := fun y => cov (f y)
  let S := (a.inverse f).pairing (b.inverse f) (c.inverse f) cov' p
  refine ⟨S,Across.of_cover cov a b ?_⟩
  intro v V e
  have t := atlas_mul (a.inverse f) (b.inverse f) (c.inverse f) cov' p
    (v := v) (f.preimage_mono e)
  rw [a.inverse_vector f e,b.inverse_vector f e,c.inverse_vector f e] at t
  rw [along_refl,along_refl,along_refl,← a.product_vector b T e]
  exact t.symm

def inverseImage (T : TensorPairing M N L) (l : locallyFreeOne M)
    (m : locallyFreeOne N) (f : Y ⟶ X) :=
  (T.inverse_exists l m f).choose

theorem inverse_across (T : TensorPairing M N L) (l : locallyFreeOne M)
    (m : locallyFreeOne N) (f : Y ⟶ X) :
    T.Across (T.inverseImage l m f) (Iso.refl _) (Iso.refl _) (Iso.refl _) :=
  (T.inverse_exists l m f).choose_spec

end
end ACSP.Inversion.ProjectivePair.Cech.TensorPairing
