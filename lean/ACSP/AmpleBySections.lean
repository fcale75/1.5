import ACSP.NonvanishingProduct

/-! # Ampleness by an affine cover of nonvanishing loci -/
namespace ACSP.Polarization
open Inversion AlgebraicGeometry CategoryTheory
open Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem PointFrames
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
variable {X Y : Scheme.{0}} {M N L : X.Modules}
variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

theorem cuts.pull {R : PicardSystem X A} {a : A} {U : Set X}
    (h : cuts R a U) (Q : PicardSystem Y B) (f : Y ⟶ X) :
    cuts Q (R.pullClass Q f a) (f ⁻¹' U) := by
  obtain ⟨s,rfl⟩ := h
  have line : LineBundle (R.rep a) := by
    intro x
    obtain ⟨W,m,z,e⟩ := R.line a x
    refine ⟨W,m,z,?_,e⟩
    have t := e W le_rfl
    unfold LocalFrameMap.res at t
    change TensorFrame.Generator Γ(X,W)
      ((R.rep a).presheaf.map (𝟙 (Opposite.op W)) z) at t
    rw [(R.rep a).presheaf.map_id] at t
    exact t
  refine ⟨(alongSection (R.comparison Q f a)).app ⊤ s,?_⟩
  ext y
  exact alongSection_near (R.comparison Q f a) line y (U := ⊤) trivial s

def ampleClass (R : PicardSystem X A) (a : A) : Prop :=
  ∀ x : X, ∃ (n : ℕ) (_ : 0 < n) (U : X.Opens),
    x ∈ U ∧ IsAffineOpen U ∧ cuts R (n • a) U

def ample (M : X.Modules) : Prop :=
  ∃ (A : Type) (_ : AddCommGroup A) (R : PicardSystem X A) (a : A),
    Nonempty (M ≅ R.rep a) ∧ ampleClass R a

theorem ample_iff (R : PicardSystem X A) (a : A) :
    ample (R.rep a) ↔ ampleClass R a := by
  refine ⟨?_, fun h => ⟨A,_,R,a,⟨Iso.refl _⟩,h⟩⟩
  rintro ⟨B,bg,Q,b,⟨i⟩,h⟩ x
  have eq := (Q.pull_iff R (𝟙 X) b a).mpr ⟨(Scheme.Modules.pullbackId X).app _ ≪≫ i.symm⟩
  obtain ⟨n,pos,U,m,aff,s⟩ := h x
  have t := s.pull R (𝟙 X)
  rw [map_nsmul,eq] at t
  exact ⟨n,pos,U,m,aff,t⟩

theorem ample_power (R : PicardSystem X A) (a : A) (h : ample (R.rep a))
    (m : ℕ) (pos : 0 < m) : ample (R.rep (m • a)) := by
  apply (ample_iff R _).mpr
  intro x
  obtain ⟨n,hn,U,hx,aff,s⟩ := (ample_iff R a).mp h x
  refine ⟨n,hn,U,hx,aff,?_⟩
  rw [smul_comm]
  exact s.power pos

end
end ACSP.Polarization
