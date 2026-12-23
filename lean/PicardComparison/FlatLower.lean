import RankFunctions
import ACSP.EulerAmpleBounds

/-! # One side of the section estimate for arbitrary finite flat covers

Clear the poles of a basis at the generic point by a fixed ample twist.
There is no separability hypothesis.
-/
namespace ACSP.Polarization.Euler
open AlgebraicGeometry CategoryTheory Inversion Inversion.ProjectivePair.Cech LocalFrameMap
open Module PicardSystem FiniteDegree
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
variable {k : Type} [Field k]
section
variable {X Y : Scheme.{0}} {M N L : X.Modules} {U : X.Opens}
    (p : X ⟶ Spec (CommRingCat.of k)) {f : Y ⟶ X}

theorem flat_lower [AlgebraicGeometry.IsIntegral X] (n : locallyFreeOne N)
    {u : Γ(N,U)} (hu : FrameOn N U u) (ne : (U : Set X).Nonempty)
    {d : ℕ} (b : Fin d → Γ(Y,f ⁻¹ᵁ U))
    (ind : ∀ c : Fin d → Γ(X,U), (∑ i, b i * f.app U (c i)) = 0 → ∀ i, c i = 0)
    [Module.Finite k (Sections p N ⊤)] [Module.Finite k (Sections p (directImage L f) ⊤)]
    (S : TensorPairing M N L) (m : locallyFreeOne M)
    {e : Γ(M,U)} (he : FrameOn M U e)
    (ext : ∀ i, ∃ z : Γ((Scheme.Modules.pullback f).obj M,⊤),
      LocalFrameMap.res _ le_top z = b i • pullSection f M U e) :
    d * finrank k (Sections p N ⊤) ≤ finrank k (Sections p (directImage L f) ⊤) := by
  obtain ⟨T,eq⟩ := pull_product f S m n he hu
  choose z hz using ext
  let g := pull_generator f hu
  let w := pull_generator f (PointFrames.product_frame S he hu)
  have gu : TensorFrame.Generator Γ(X,U) u := by
    have h := hu U le_rfl
    rw [same_open] at h
    exact h
  let i := onSections p (pull f N) ⊤
  have c (t : Sections p N ⊤) : coord g (i t) = f.app U (coord gu t) := by
    apply g.1
    change coord g (pullSection f N ⊤ t) • _ = _ • _
    refine (coord_eq g (i t)).trans ((pull_res f U t).trans ?_)
    exact (congrArg (pullSection f N U) (coord_eq gu t).symm).trans (pull_smul f _ _)
  let l := fun j => (productMap p T (z j)).comp i
  let v : Sections p (directImage L f) ⊤ →+ Γ(Y,f ⁻¹ᵁ U) := coord w
  have mul (j) (t : Sections p N ⊤) : v (l j t) = b j * f.app U (coord gu t) := by
    rw [← c]
    exact product_coord T eq g w (hz j) (i t)
  let a : (Fin d → Sections p N ⊤) →ₗ[k] Sections p (directImage L f) ⊤ :=
    ∑ j, (l j).comp (LinearMap.proj j)
  have inj : Function.Injective a := by
    apply (injective_iff_map_eq_zero a).mpr
    intro t ht
    have et := congrArg v ht
    rw [show a t = ∑ j, l j (t j) by simp only [a,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply]] at et
    simp only [map_sum,mul,map_zero] at et
    funext j
    apply coord_inj gu n ne
    rw [Pi.zero_apply,map_zero]
    exact ind (fun s => coord gu (t s)) et j
  simpa only [finrank_pi_fintype,Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_fin]
    using LinearMap.finrank_le_finrank_of_injective inj
end

variable {X Y : Over (Spec (CommRingCat.of k))}
    {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (P : PicardSystem X.left A) (Q : PicardSystem Y.left B) (f : X ⟶ Y)
    [IsProper X.hom] [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]
    [AlgebraicGeometry.IsIntegral X.left] [IsFinite f.left] [Flat f.left] [Surjective f.left]

theorem flat_lower_sections (cx : lineFinite X) (cy : lineFinite Y) (h : B) (amp : ample (Q.rep h)) :
    ∃ j : ℕ, 0 < j ∧ ∃ r : ℕ, ∀ n : ℕ,
      degree f.left * sections Q (n • j • h) ≤
        sections P ((n+r) • Q.pullClass P f.left (j • h)) := by
  have := QuasiCompact.compactSpace_of_compactSpace X.hom
  have := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  let x : X.left := Classical.arbitrary _
  obtain ⟨j,pos,U,mem,aff,cut⟩ := (ample_iff Q h).mp amp (f.left x)
  have ne : (f.left ⁻¹ᵁ U : Set X.left).Nonempty := ⟨x,mem⟩
  obtain ⟨b,ind⟩ := rank_functions f.left aff ⟨_,mem⟩
  obtain ⟨r,e,he,ext⟩ := extend_functions f.left Q _ cut ne b
  refine ⟨j,pos,r,fun n => ?_⟩
  obtain ⟨u,hu⟩ := frame_power Q _ cut n
  have := finite_sections Q cy (n • j • h)
  have := finite_direct P Q f cx (r • j • h + n • j • h)
  have e := flat_lower Y.hom (f := f.left) (Q.line _) hu ⟨_,mem⟩ b ind (Q.product _ _) (Q.line _) he ext
  rw [(pull_equiv P Q f _).finrank_eq,← add_smul,add_comm r n,map_nsmul] at e
  exact e

end
end ACSP.Polarization.Euler
#print axioms ACSP.Polarization.Euler.flat_lower_sections
