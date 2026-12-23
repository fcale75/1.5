import ACSP.HurwitzSplittingLifts

/-! # Adjoining a signed transposition

It suffices to add a signed interchange of two planes. Its action
on the third plane is trivial, and it belongs to a group of linear
changes on the first two variables with no additive characters.
-/
namespace ACSP.Hurwitz.Inflation
open ProductCohomology Module
noncomputable section

variable {G L P F k : Type} [Group G] [Group L] [Group P] [Field F] [Field k]

variable {D : Type} [Group D] (ρ : G →* Functions F k ≃ₗ[k] Functions F k)
    (ι : L →* G)

structure AxisTest (a : G) (σ : L →* L) (P D : Type) [Group P] [Group D] where
  axis : P →* L
  fixed : ∀ g, σ (axis g) = axis g
  line : Set (Space F)
  detects : DetectsOrigin (ρ.comp (ι.comp axis)) line
  lam : D →* G
  member : ∃ t, lam t = a
  no : NoAdd D k
  central : ∀ s g, lam s * ι (axis g) = ι (axis g) * lam s
  pointwise : ∀ s v x, x ∈ line → ρ (lam s) v x = v x

variable [CharP k 2] (a : G) (σ : L →* L) (conj : ∀ x, a * ι (σ x) = ι x * a)
    (axis : AxisTest ρ ι a σ P D)
    (norm : ∀ g v, symmetrize F k (ρ g v) = ρ g (symmetrize F k v))
    (stable : ∀ g v, v ∈ S F k → ρ g v ∈ S F k)
    (free : NoFixed (ρ.comp ι)) (one : FirstZero (ρ.comp ι))
    {β : G → G → Functions F k} (h : Two ρ β) (mem : ∀ x y, β x y ∈ S F k)
    {d : L → Functions F k} (md : ∀ x, d x ∈ S F k)
    (hd : ∀ x y, β (ι x) (ι y) = boundary (ρ.comp ι) d x y)

include conj axis norm stable free one h mem md hd in
theorem signed_lift : ∃ u ∈ S F k, Compatible ρ ι β d a u := by
  have c := conjugate_one ρ ι a σ conj h hd
  have s (x : L) : difference ρ ι a σ β d x ∈ S F k :=
    (S F k).sub_mem ((S F k).sub_mem (stable _ _ (md _)) (md _))
      ((S F k).sub_mem (mem _ _) (mem _ _))
  obtain ⟨u,even,hu⟩ := even_primitive (ρ.comp ι) (fun g => norm (ι g)) free one _ c s
  obtain ⟨t,ht⟩ := axis.member
  obtain ⟨v,mv,hv⟩ := axis_defect ρ (ι.comp axis.axis) axis.line h mem axis.lam axis.no
    axis.central axis.pointwise t
  have van : (u+v) 0 = 0 := by
    apply axis.detects
    intro g x hx
    have e := congrFun (hu (axis.axis g)) x
    have z := hv g x hx
    have l := axis.pointwise t (d (axis.axis g)) x hx
    rw [ht] at l z
    rw [difference,axis.fixed,Pi.sub_apply,Pi.sub_apply,l,sub_self,
      show crossing β a (ι (axis.axis g)) (ι (axis.axis g)) =
        defect β a ((ι.comp axis.axis) g) from rfl,z,diff,diff,Pi.sub_apply,Pi.sub_apply] at e
    change ρ (ι (axis.axis g)) (u+v) x = (u+v) x
    rw [map_add,Pi.add_apply,Pi.add_apply]
    change 0 - (ρ (ι (axis.axis g)) v x - v x) =
      ρ (ι (axis.axis g)) u x - u x at e
    rw [zero_sub,neg_sub,sub_eq_sub_iff_add_eq_add] at e
    exact e.symm.trans (add_comm _ _)
  rw [Pi.add_apply,mv.1,add_zero] at van
  refine ⟨u,⟨van,(norm_zero _).mp even⟩,?_⟩
  intro y
  refine ⟨σ y,conj y,?_⟩
  have e := hu y
  rw [difference,crossing,diff,MonoidHom.comp_apply] at e
  unfold product
  rw [show ρ (ι y) u = (ρ a (d (σ y)) - d y -
    (β a (ι (σ y)) - β (ι y) a)) + u from sub_eq_iff_eq_add.mp e.symm]
  abel

include conj axis norm stable free one h mem md hd in
theorem normalizer_split (inj : Function.Injective ι) (U : Subgroup G)
    (cover : ∀ g : U, ∃ x : L, g.val = ι x ∨ g.val = a * ι x) :
    ∃ f : U → Functions F k, (∀ g, f g ∈ S F k) ∧
      ∀ x y, β x.val y.val = boundary (ρ.comp U.subtype) f x y := by
  obtain ⟨u,mu,hu⟩ := signed_lift ρ ι a σ conj axis norm stable free one h mem md hd
  apply extend_splitting ρ ι β d h inj free
  intro g
  obtain ⟨x,hx|hx⟩ := cover g
  · rw [hx]
    exact ⟨d x,md x,compatible_inside ρ ι β d hd x⟩
  rw [hx]
  exact ⟨_,(S F k).sub_mem ((S F k).add_mem mu (stable a _ (md x))) (mem _ _),
    compatible_mul ρ ι β d h hu (compatible_inside ρ ι β d hd x)⟩

end
end ACSP.Hurwitz.Inflation
