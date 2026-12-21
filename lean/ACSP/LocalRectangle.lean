import ACSP.BorelRegularization

/-! # Local splitting of a measurable cocycle with values of order dividing two -/
namespace ACSP.Kernel
noncomputable section
open Topology Filter Set
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
open ACSP.Category
variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [BaireSpace G] [BaireSpace (G × G)]

omit [SecondCountableTopology G] in
theorem rectangle_value (c : G × G → Circle) (m : Measurable c) (two : ∀ z, c z + c z = 0)
    (coc : ∀ x y z, c (x,y) + c (x*y,z) = c (y,z) + c (x,y*z))
    {W : Set (G × G)} {a : Circle} (value : ∀ᶠ z in residual (G × G), z ∈ W → c z = a)
    {A B S T : Set G} (aS : A ⊆ S) (bT : B ⊆ T) (o : IsOpen A) (p : IsOpen B) (n : B.Nonempty) (sub : S ×ˢ T ⊆ W)
    (x : G) (right : ∀ g ∈ A, g*x ∈ S) (left : ∀ h ∈ B, x*h ∈ T) :
    ∃ b : Circle, ∀ᶠ g in residual G, g ∈ A → c (g,x) = b := by
  refine generic_value (fun g => c (g,x)) (fun h => c (x,h))
    (m.comp (measurable_id.prodMk measurable_const))
    (m.comp (measurable_const.prodMk measurable_id)) (fun h => two (x,h)) o p n ?_
  have io : IsOpenMap (id : G → G) := fun t ot => by simpa using ot
  have r := (tendsto_residual_of_isOpenMap
    ((continuous_id.mul continuous_const).prodMap continuous_id)
    ((isOpenMap_mul_right x).prodMap io)).eventually value
  have l := (tendsto_residual_of_isOpenMap
    (continuous_id.prodMap (continuous_const.mul continuous_id))
    (io.prodMap (isOpenMap_mul_left x))).eventually value
  filter_upwards [r,l] with z hr hl g h
  suffices c (z.1,x) + a = c (x,z.2) + a from add_right_cancel this
  exact (congrArg (c (z.1,x) + ·) (hr (sub ⟨right _ g,bT h⟩)).symm).trans
    ((coc _ _ _).trans (congrArg (c (x,z.2) + ·) (hl (sub ⟨aS g,left _ h⟩))))


theorem local_rectangle (c : G × G → Circle) (m : Measurable c)
    (two : ∀ z, c z + c z = 0)
    (coc : ∀ x y z, c (x,y) + c (x*y,z) = c (y,z) + c (x,y*z)) :
    ∃ (U : Set G) (t : G → Circle), IsOpen U ∧ 1 ∈ U ∧ Measurable t ∧
      ∀ x ∈ U, ∀ y ∈ U, t x + t y - t (x*y) = c (x,y) := by
  obtain ⟨a,W,o,⟨⟨g,h⟩,n⟩,_,value⟩ := constant_open c m two isOpen_univ univ_nonempty
  obtain ⟨S,T,s,p,gs,ht,sub⟩ := isOpen_prod_iff.mp o g h n
  obtain ⟨A,V,oa,ov,ga,ev,sv⟩ := isOpen_prod_iff.mp (s.preimage continuous_mul)
    g 1 (by simpa using gs)
  obtain ⟨L,B,ol,ob,el,hb,tl⟩ := isOpen_prod_iff.mp (p.preimage continuous_mul)
    1 h (by simpa using ht)
  have aS : A ⊆ S := fun x hx => by simpa using (show x*1 ∈ S from @sv (x,1) ⟨hx,ev⟩)
  have bT : B ⊆ T := fun x hx => by simpa using (show 1*x ∈ T from @tl (1,x) ⟨el,hx⟩)
  obtain ⟨t,mt,_,gt⟩ := measurable_generic (fun z : G × G => c (z.2,z.1))
    (m.comp (measurable_snd.prodMk measurable_fst)) (fun _ => two _) oa ⟨g,ga⟩
  let P := V ∩ L
  have e : (1:G) ∈ P := ⟨ev,el⟩
  have generic (x : G) (hx : x ∈ P) : ∀ᶠ z in residual G, z ∈ A → c (z,x) = t x := by
    obtain ⟨b,r⟩ := rectangle_value c m two coc value aS bT oa ob ⟨h,hb⟩ sub x
      (fun z hz => @sv (z,x) ⟨hz,hx.1⟩) (fun z hz => @tl (x,z) ⟨hx.2,hz⟩)
    rw [gt x b r]
    exact r
  obtain ⟨M,N,om,on',em,en,mn⟩ := isOpen_prod_iff.mp ((ov.inter ol).preimage continuous_mul)
    1 1 (by simpa [P] using e)
  have og : IsOpen {x : G | g*x ∈ A} := oa.preimage (continuous_const.mul continuous_id)
  refine ⟨(M ∩ N) ∩ {x | g*x ∈ A},t,(om.inter on').inter og,
    ⟨⟨em,en⟩,by simpa using ga⟩,mt,fun x hx y hy => ?_⟩
  have mem (u : G) (hu : u ∈ M) : u ∈ P := by simpa using (show u*1 ∈ P from @mn (u,1) ⟨hu,en⟩)
  have gh := (tendsto_residual_of_isOpenMap (continuous_id.mul continuous_const)
    (isOpenMap_mul_right x)).eventually (generic y (mem y hy.1.1))
  have op : IsOpen (A ∩ {z : G | z*x ∈ A}) := oa.inter
    (oa.preimage (continuous_id.mul continuous_const))
  obtain ⟨z,⟨hz,hzx⟩,r,s',u⟩ := meet_open op ⟨g,ga,hx.2⟩
    ((generic x (mem x hx.1.1)).and (gh.and (generic (x*y) (@mn (x,y) ⟨hx.1.1,hy.1.2⟩))))
  rw [← r hz,← s' hzx,← u hz]
  exact sub_eq_iff_eq_add.mpr (coc z x y)

end
end ACSP.Kernel
