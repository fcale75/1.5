import ACSP.GenericValue
import ACSP.SmallCircle

/-!
# A Borel splitting on a small subgroup

Choose an open rectangle A × B on which the 2-torsion cocycle
is generically constant. Shrink to cosets A = aV and B = Vb.
For x in V the cocycle identity gives c(g,x) = c(x,h) generically
for (g,h) in the rectangle. Its common generic value t(x) is Borel.
Applying the cocycle identity to (g,x,y) proves δt = c on V.
-/
namespace ACSP.Kernel
open Topology Filter Set ACSP.Category
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TotallyDisconnectedSpace G]

theorem coset_rectangle (L : Subgroup G) (op : IsOpen (L : Set G))
    (cp : IsCompact (L : Set G)) {W : Set (G × G)} (o : IsOpen W) (ne : W.Nonempty) :
    ∃ (V : Subgroup G) (A B : Set G), IsOpen (V : Set G) ∧
      IsOpen A ∧ A.Nonempty ∧ IsOpen B ∧ B.Nonempty ∧ A ×ˢ B ⊆ W ∧
      ∀ x ∈ V, (∀ g ∈ A, g*x ∈ A) ∧ (∀ h ∈ B, x*h ∈ B) := by
  obtain ⟨⟨a,b⟩,m⟩ := ne
  obtain ⟨S,T,s,t,ha,hb,sub⟩ := isOpen_prod_iff.mp o a b m
  let P := {x : G | a*x ∈ S} ∩ {x : G | x*b ∈ T}
  have one : (1:G) ∈ P := ⟨by simpa using ha,by simpa using hb⟩
  have u : IsOpen P := (s.preimage (continuous_const.mul continuous_id)).inter
    (t.preimage (continuous_id.mul continuous_const))
  obtain ⟨V,v,k⟩ := open_inside L op cp u one
  refine ⟨V,(a * ·) '' V,(· * b) '' V,v,isOpenMap_mul_left a _ v,
    ⟨_,1,V.one_mem,rfl⟩,isOpenMap_mul_right b _ v,⟨_,1,V.one_mem,rfl⟩,?_,?_⟩
  · rintro ⟨_,_⟩ ⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩
    exact sub ⟨(k hx).1,(k hy).2⟩
  intro x hx
  constructor
  · rintro _ ⟨y,hy,rfl⟩
    exact ⟨y*x,V.mul_mem hy hx,(mul_assoc _ _ _).symm⟩
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨x*y,V.mul_mem hx hy,mul_assoc _ _ _⟩

variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [BaireSpace G] [BaireSpace (G × G)]

omit [TotallyDisconnectedSpace G] [SecondCountableTopology G] in
theorem common_value (c : G × G → Circle) (m : Measurable c) (two : ∀ z, c z + c z = 0)
    (coc : ∀ x y z, c (x,y) + c (x*y,z) = c (y,z) + c (x,y*z))
    {W : Set (G × G)} {a : Circle} (value : ∀ᶠ z in residual (G × G), z ∈ W → c z = a)
    {A B : Set G} (o : IsOpen A) (p : IsOpen B) (n : B.Nonempty) (sub : A ×ˢ B ⊆ W)
    (x : G) (right : ∀ g ∈ A, g*x ∈ A) (left : ∀ h ∈ B, x*h ∈ B) :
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
  exact (congrArg (c (z.1,x) + ·) (hr (sub ⟨right _ g,h⟩)).symm).trans
    ((coc _ _ _).trans (congrArg (c (x,z.2) + ·) (hl (sub ⟨g,left _ h⟩))))

theorem split_rectangle (L : Subgroup G) (op : IsOpen (L : Set G))
    (cp : IsCompact (L : Set G)) (c : G × G → Circle) (m : Measurable c)
    (two : ∀ z, c z + c z = 0)
    (coc : ∀ x y z, c (x,y) + c (x*y,z) = c (y,z) + c (x,y*z)) :
    ∃ (V : Subgroup G) (t : G → Circle), IsOpen (V : Set G) ∧ Measurable t ∧
      (∀ x, t x + t x = 0) ∧ ∀ x ∈ V, ∀ y ∈ V, t x + t y - t (x*y) = c (x,y) := by
  obtain ⟨a,W,o,n,_,value⟩ := constant_open c m two isOpen_univ univ_nonempty
  obtain ⟨V,A,B,v,p,na,q,nb,sub,stable⟩ := coset_rectangle L op cp o n
  obtain ⟨t,mt,tt,gt⟩ := measurable_generic (fun z : G × G => c (z.2,z.1))
    (m.comp (measurable_snd.prodMk measurable_fst)) (fun _ => two _) p na
  have generic (x : G) (hx : x ∈ V) : ∀ᶠ g in residual G, g ∈ A → c (g,x) = t x := by
    obtain ⟨b,h⟩ := common_value c m two coc value p q nb sub x (stable x hx).1 (stable x hx).2
    rw [gt x b h]
    exact h
  refine ⟨V,t,v,mt,tt,fun x hx y hy => ?_⟩
  have gh := (tendsto_residual_of_isOpenMap (continuous_id.mul continuous_const)
    (isOpenMap_mul_right x)).eventually (generic y hy)
  obtain ⟨g,hg,r,s,u⟩ := meet_open p na
    ((generic x hx).and (gh.and (generic (x*y) (V.mul_mem hx hy))))
  rw [← r hg,← s ((stable x hx).1 g hg),← u hg]
  exact sub_eq_iff_eq_add.mpr (coc g x y)

end
end ACSP.Kernel
