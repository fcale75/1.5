import ACSP.EulerSectionPower
namespace ACSP.Polarization.Euler
open AlgebraicGeometry CategoryTheory Inversion Inversion.ProjectivePair.Cech LocalFrameMap
noncomputable section
set_option maxHeartbeats 2400000
variable {X Y : Scheme.{0}} {M N L : X.Modules} {U : X.Opens}

open PicardSystem PointFrames
variable {B : Type} [AddCommGroup B]
variable (f : Y ⟶ X)

theorem pull_res (V : X.Opens) (s : Γ(M,⊤)) :
    LocalFrameMap.res _ (show f ⁻¹ᵁ V ≤ ⊤ from le_top) (pullSection f M ⊤ s) =
      pullSection f M V (LocalFrameMap.res M le_top s) :=
  (naturality (pull f M) le_top s).symm

theorem local_powers [IsFinite f] (Q : PicardSystem X B) (a : B)
    (cut : cuts Q a U) :
    ∃ t : ∀ m : ℕ, 0 < m → Γ(Q.rep (m • a),⊤),
      (∀ m (hm : 0 < m), FrameOn (Q.rep (m • a)) U
        (LocalFrameMap.res _ le_top (t m hm))) ∧
      ∀ x : Y, ∃ V : Y.Opens, x ∈ V ∧ IsAffineOpen V ∧
        ∃ c : Γ(Y,V), Y.basicOpen c = V ⊓ f ⁻¹ᵁ U ∧
          ∀ m (hm : 0 < m), ∃ e, FrameOn ((Scheme.Modules.pullback f).obj (Q.rep (m • a))) V e ∧
            LocalFrameMap.res _ le_top (pullSection f _ ⊤ (t m hm)) = c^m • e := by
  obtain ⟨s,hs⟩ := cut
  choose t ht using section_power Q a s
  refine ⟨t,?_,?_⟩
  · intro m hm
    let e := LocalFrameMap.res (Q.rep a) (show U ≤ ⊤ from le_top) s
    have fr : FrameOn (Q.rep a) U e := frame_of_near fun x hx =>
      (generates_restrict le_top x hx s).mpr (show x ∈ locus _ s by rw [hs]; exact hx)
    obtain ⟨u,hu,eq⟩ := ht m hm U e fr 1 (one_smul _ _).symm
    rw [eq,one_pow,one_smul]
    exact hu
  intro x
  obtain ⟨V,_,⟨aff,e,he⟩,mem⟩ := affine_frame (Q.line a) ⊤ (f x) trivial
  have gen := he V le_rfl
  rw [same_open] at gen
  obtain ⟨c,hc⟩ := gen.2 (LocalFrameMap.res _ le_top s)
  have op := basic_of_cut hs he hc.symm
  refine ⟨f ⁻¹ᵁ V,mem,aff.preimage f,f.app V c,?_,?_⟩
  · rw [← Scheme.preimage_basicOpen,op]
    rfl
  intro m hm
  obtain ⟨u,hu,eq⟩ := ht m hm V e he c hc.symm
  refine ⟨_,inverseImage_frame f hu,?_⟩
  rw [pull_res,eq,LocalFrameMap.pull_smul,map_pow]

end
end ACSP.Polarization.Euler
