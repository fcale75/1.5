import ACSP.EulerUniformDenominator
import ACSP.EulerPullPowers

namespace ACSP.Polarization.Euler
open AlgebraicGeometry CategoryTheory Inversion Inversion.ProjectivePair.Cech LocalFrameMap
noncomputable section
set_option maxHeartbeats 2400000
variable {X Y : Scheme.{0}} {M N L : X.Modules} {U : X.Opens}

open PicardSystem PointFrames
variable {B : Type} [AddCommGroup B]
theorem extend_functions [CompactSpace Y] [AlgebraicGeometry.IsIntegral Y]
    (f : Y ⟶ X) [IsFinite f] (Q : PicardSystem X B) (a : B)
    (cut : cuts Q a U) (ne : (f ⁻¹ᵁ U : Set Y).Nonempty)
    {G : Type} [Fintype G] (b : G → Γ(Y,f ⁻¹ᵁ U)) :
    ∃ (r : ℕ) (e : Γ(Q.rep (r • a),U)), FrameOn (Q.rep (r • a)) U e ∧
      ∀ i, ∃ z : Γ((Scheme.Modules.pullback f).obj (Q.rep (r • a)),⊤),
        LocalFrameMap.res _ le_top z = b i • pullSection f _ U e := by
  obtain ⟨t,fr,eq⟩ := local_powers f Q a cut
  obtain ⟨r,hr,h⟩ := common_power (fun m => (Scheme.Modules.pullback f).obj (Q.rep (m • a)))
    (fun m hm => pullSection f _ ⊤ (t m hm)) _ eq ne b
  refine ⟨r,_,fr r hr,fun i => ?_⟩
  obtain ⟨z,hz⟩ := h i
  exact ⟨z,hz.trans (congrArg (fun x => b i • x) (pull_res f U (t r hr)))⟩

end
end ACSP.Polarization.Euler
