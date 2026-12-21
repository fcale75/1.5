import ACSP.ConnectedDouble

/-! # Separating the real factors of an adelic cocycle -/
namespace ACSP.Kernel
noncomputable section
open Topology Filter Set
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {R : Type} [Group R] [SecondCountableTopology G]
variable {L : Type} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [SimplyConnectedSpace L] [LocallyPathConnectedSpace L] [SecondCountableTopology L]
    [BaireSpace L] [BaireSpace (L × L)]
variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace L] [BorelSpace L]
    {ρ : R →* G} {σ : R →* L}
local notation "i₁" => MonoidHom.inl G L
local notation "i₂" => MonoidHom.inr G L

omit [TopologicalSpace G] [SecondCountableTopology G] [SecondCountableTopology L]
    [BorelSpace G] [IsTopologicalGroup G] [LocallyPathConnectedSpace L] [BaireSpace (L × L)] in
theorem cross_sign (b : borelCocycles (ρ.prod σ)) (two : ∀ p, b.val p + b.val p = 0)
    (x : L) (g : G) : b.val (i₂ x,i₁ g) = b.val (i₁ g,i₂ x) := by
  let d := fun y => b.val (i₂ y,i₁ g) - b.val (i₁ g,i₂ y)
  have mi : Measurable i₂ := measurable_const.prodMk measurable_id
  have md : Measurable d := (b.property.1.comp (mi.prodMk measurable_const)).sub
    (b.property.1.comp (measurable_const.prodMk mi))
  have coc := b.property.2.2.2.1
  have comm (y : L) : i₂ y * i₁ g = i₁ g * i₂ y := by simp
  have add (y z : L) : d (y*z) = d y + d z := by
    have e := coc (i₂ y) (i₂ z) (i₁ g)
    have f := coc (i₂ y) (i₁ g) (i₂ z)
    have h := coc (i₁ g) (i₂ y) (i₂ z)
    rw [comm] at e
    rw [comm] at f
    unfold d
    rw [map_mul]
    rw [eq_sub_of_add_eq' e,eq_sub_of_add_eq h.symm,eq_sub_of_add_eq' f.symm]
    abel
  exact sub_eq_zero.mp (connected_sign md add (fun y => by
    unfold d
    rw [sub_add_sub_comm,two,two,sub_zero]) x)

omit [TopologicalSpace G] [SecondCountableTopology G] [BorelSpace G] [IsTopologicalGroup G] in
theorem archimedean_separation (b : borelCocycles (ρ.prod σ))
    (two : ∀ p, b.val p + b.val p = 0) :
    ∃ t : G × L → Circle, Measurable t ∧ ∀ x y,
      b.val (x,y) = b.val (i₁ x.1,i₁ y.1) + (t x + t y - t (x*y)) := by
  let c := fun p : L × L => b.val (i₂ p.1,i₂ p.2)
  have mi : Measurable i₂ := measurable_const.prodMk measurable_id
  have mc : Measurable c := b.property.1.comp ((mi.comp measurable_fst).prodMk
    (mi.comp measurable_snd))
  have coc (x y z : L) : c (x,y) + c (x*y,z) = c (y,z) + c (x,y*z) := by
    unfold c
    rw [map_mul,map_mul]
    exact b.property.2.2.2.1 _ _ _
  obtain ⟨U,t,op,one,mt,law⟩ := local_rectangle c mc (fun _ => two _) coc
  obtain ⟨u,mu,hu⟩ := continue_splitting mc (by
    intro x
    unfold c
    rw [map_one,b.property.2.2.1]) coc op one mt law
  have mj : Measurable i₁ := measurable_id.prodMk measurable_const
  refine ⟨fun p => u p.2 - b.val (i₁ p.1,i₂ p.2),(mu.comp measurable_snd).sub
    (b.property.1.comp ((mj.comp measurable_fst).prodMk (mi.comp measurable_snd))),?_⟩
  intro x y
  have comm : Commute (i₂ x.2) (i₁ y.1) := by simp [Commute,SemiconjBy]
  have e := product_cocycle b.val b.property.2.2.2.1 (a := i₁ x.1) (z := i₂ y.2)
    comm (cross_sign b two _ _)
  have pair (w : G × L) : i₁ w.1 * i₂ w.2 = w := by simp
  have a : b.val (i₂ x.2,i₂ y.2) = u x.2 + u y.2 - u (x.2*y.2) := hu _ _
  rw [pair x,pair y,a,← map_mul,← map_mul] at e
  rw [e]
  simp only [Prod.fst_mul,Prod.snd_mul]
  abel

end
end ACSP.Kernel
