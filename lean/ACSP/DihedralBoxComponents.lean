import ACSP.AdelicBox

/-! # Separating one coordinate of a compact open product -/
namespace ACSP.LocalGroups.Box
noncomputable section
variable {ι : Type} {G : LocalGroups ι} (S : G.Box) (v : ι)
local notation "J" => {w : ι // w ≠ v}

def component : S.level.toSubgroup →* (S.U v).toSubgroup where
  toFun g := ⟨g.val v,g.property v⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem component_continuous : Continuous (S.component v) :=
  (((G.projection v).comp continuous_subtype_val)).subtype_mk _

theorem supported (x : (S.U v).toSubgroup) :
    ∃ g : S.level.toSubgroup, S.component v g = x ∧ ∀ w : J, g.val w.val = 1 := by
  let h := (G.factor v).incl x.val
  have left : h v = x.val := (G.factor v).left _
  have other (w : ι) (ne : w ≠ v) : h w = 1 := G.disjoint ne _
  have mem : h ∈ S.level := by
    intro w
    by_cases e : w = v
    · subst w
      rw [left]
      exact x.property
    rw [other w e]
    exact (S.U w).one_mem
  exact ⟨⟨h,mem⟩,Subtype.ext left,fun w => other _ w.property⟩

variable {X : ι → Type} [∀ i, Monoid (X i)] {Y : Type} [Monoid Y]
    (f : ∀ i, G.G i →* X i) (z : (S.U v).toSubgroup →* Y)

def combine : S.level.toSubgroup →* ((∀ w : J, X w.val) × Y) :=
  (MonoidHom.pi fun w : J => (f w.val).comp
    ((G.factor w.val).proj.comp S.level.toSubgroup.subtype)).prod (z.comp (S.component v))

theorem combine_injective (hf : ∀ i, Function.Injective (f i)) (hz : Function.Injective z) :
    Function.Injective (S.combine v f z) := by
  intro g h e
  apply Subtype.ext
  apply RestrictedProduct.ext
  intro w
  by_cases a : w = v
  · subst w
    exact congrArg Subtype.val (hz (show z (S.component v g) = z (S.component v h) from
      congrArg Prod.snd e))
  exact hf w (congrFun (congrArg Prod.fst e) ⟨w,a⟩)

theorem combine_continuous [∀ i, TopologicalSpace (X i)] [TopologicalSpace Y]
    (hf : ∀ i, Continuous (f i)) (hz : Continuous z) : Continuous (S.combine v f z) :=
  (continuous_pi fun w : J => (hf w.val).comp
    ((G.projection w.val).comp continuous_subtype_val)).prodMk (hz.comp (S.component_continuous v))

theorem combine_range {y : Y} (h : y ∈ Set.range z) :
    (1,y) ∈ Set.range (S.combine v f z) := by
  obtain ⟨x,rfl⟩ := h
  obtain ⟨g,e,o⟩ := S.supported v x
  refine ⟨g,Prod.ext ?_ (congrArg z e)⟩
  funext w
  change f w.val (g.val w.val) = 1
  rw [o,map_one]

end
end ACSP.LocalGroups.Box
