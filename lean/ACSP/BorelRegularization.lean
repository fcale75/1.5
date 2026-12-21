import ACSP.CocycleCosets

/-! # Regularization of a Borel 2-cocycle whose class is killed by two -/
namespace ACSP.Kernel
open Topology
noncomputable section

theorem borel_half : ∃ v : Circle → Circle, Measurable v ∧
    (∀ z, v z + v z = z) ∧ v 0 = 0 := by
  let r := fun z : Circle => ((AddCircle.measurableEquivIco 1 0) z).val
  have mr : Measurable r := measurable_subtype_coe.comp
    (AddCircle.measurableEquivIco 1 0).measurable
  let w := fun z => ((r z / 2 : ℝ) : Circle)
  have mw : Measurable w := AddCircle.measurable_mk'.comp (mr.div_const 2)
  have e (z : Circle) : w z + w z = z := by
    unfold w
    rw [← AddCircle.coe_add,show r z / 2 + r z / 2 = r z by ring]
    exact AddCircle.coe_equivIco (a := 0) (y := z)
  exact ⟨fun z => w z - w 0,mw.sub measurable_const,fun z => by
    dsimp only; rw [sub_add_sub_comm,e,e,sub_zero],sub_self _⟩

variable {G : Type} [Group G]

def adjust (c : G × G → Circle) (t : G → Circle) : G × G → Circle :=
  fun z => c z - (t z.1 + t z.2 - t (z.1*z.2))

theorem adjust_cocycle {c : G × G → Circle}
    (coc : ∀ x y z, c (x,y) + c (x*y,z) = c (y,z) + c (x,y*z))
    (t : G → Circle) (x y z : G) :
    adjust c t (x,y) + adjust c t (x*y,z) = adjust c t (y,z) + adjust c t (x,y*z) := by
  unfold adjust
  rw [sub_add_sub_comm,sub_add_sub_comm,coc,mul_assoc]
  abel

variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G]

theorem adjust_measurable {c : G × G → Circle} (m : Measurable c) {t : G → Circle}
    (mt : Measurable t) : Measurable (adjust c t) :=
  m.sub (((mt.comp measurable_fst).add (mt.comp measurable_snd)).sub (mt.comp continuous_mul.measurable))

variable [TotallyDisconnectedSpace G] [BaireSpace G] [BaireSpace (G × G)]

theorem regularize (L : Subgroup G) (op : IsOpen (L : Set G)) (cp : IsCompact (L : Set G))
    (c : G × G → Circle) (m : Measurable c) (left : ∀ x, c (1,x) = 0)
    (coc : ∀ x y z, c (x,y) + c (x*y,z) = c (y,z) + c (x,y*z))
    (u : G → Circle) (mu : Measurable u) (e : ∀ x y, c (x,y) + c (x,y) = u x + u y - u (x*y)) :
    ∃ w : G → Circle, Measurable w ∧ w 1 = 0 ∧ Continuous (adjust c w) := by
  obtain ⟨a,ma,h,z⟩ := borel_half
  let f := a ∘ u
  have mf := ma.comp mu
  have one : u 1 = 0 := by simpa [left] using (e 1 1).symm
  have f1 : f 1 = 0 := by simp [f,one,z]
  have l (x : G) : adjust c f (1,x) = 0 := by simp [adjust,left,f1]
  have twice (x : G) : f x + f x = u x := h _
  have two (p : G × G) : adjust c f p + adjust c f p = 0 := by
    obtain ⟨x,y⟩ := p
    unfold adjust
    rw [sub_add_sub_comm,e,sub_add_sub_comm,add_add_add_comm,twice,twice,twice,sub_self]
  have mc := adjust_measurable m mf
  have b := adjust_cocycle coc f
  obtain ⟨V,t,o,mt,tt,ht⟩ := split_rectangle L op cp _ mc two b
  obtain ⟨s,ms,ss,hs⟩ := extend_cosets V o _ mc two b l t mt tt ht
  have zero (x y : G) (hy : y ∈ V) : adjust (adjust c f) s (x,y) = 0 :=
    sub_eq_zero.mpr (hs x y hy).symm
  have s1 : s 1 = 0 := by simpa only [one_mul,add_sub_cancel_right] using (hs 1 1 V.one_mem).trans (l 1)
  have order (p : G × G) :
      adjust (adjust c f) s p + adjust (adjust c f) s p = 0 := by
    change adjust c f p - _ + (adjust c f p - _) = _
    rw [sub_add_sub_comm,two,sub_add_sub_comm,add_add_add_comm,ss,ss,ss]
    simp
  have ct := continuous_on_cosets V o _ (adjust_measurable mc ms) order (adjust_cocycle b s) zero
  refine ⟨f+s,mf.add ms,by rw [Pi.add_apply,f1,s1,zero_add],?_⟩
  have eq : adjust c (f+s) = adjust (adjust c f) s := by
    funext p
    simp only [adjust,Pi.add_apply]
    abel
  rwa [eq]

end
end ACSP.Kernel
