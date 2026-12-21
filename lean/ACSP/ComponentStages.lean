import ACSP.ComponentAction

/-!
# Restriction to the identity component at finite levels

The character on the inverse image of R is constructed by restriction
at any level where the vector occurs. Compatibility is needed only
for restriction. Extension by zero can be chosen separately at each
level, where its composite with restriction is the identity on H¹.
-/
namespace ACSP.Levels
open Kernel
noncomputable section
variable {E A Γ k X : Type} [Group E] [Group A] [Group Γ] [Field k]
    [TopologicalSpace E] [TopologicalSpace A] [AddCommGroup X] [Module k X]
    {p : E →* A} {j : Γ →* E} {R : Subgroup A} {L : ComponentLevels R}

structure ComponentStages (j : Γ →* E) (p : E →* A) (L : ComponentLevels R)
    (k X : Type) [Field k] [AddCommGroup X] [Module k X] where
  space : L.good → Submodule k X
  cover : ∀ x, ∃ U, x ∈ space U
  smaller : ∀ U W : L.good, W.val ≤ U.val → space U ≤ space W
  read : ∀ U, space U →ₗ[k] V (pre p U.val) k
  compatible : ∀ (U W : L.good) (le : W.val ≤ U.val) (x : space U),
    read W ⟨x.val,smaller U W le x.property⟩ = restrict (Subgroup.comap_mono le) (read U x)
  extend : ∀ U, HOne j p k (OrderDual.toDual U.val) →ₗ[k] space U
  identity : ∀ U c, onComponent j p U.val (read U (extend U c)) = c

namespace ComponentStages
variable (S : ComponentStages j p L k X)

def atR (U : L.good) : S.space U →ₗ[k] V (R.comap p) k :=
  (restrict (Subgroup.comap_mono (L.contains U.val U.property))).comp (S.read U)

theorem common (U W : L.good) : ∃ Z : L.good, Z.val ≤ U.val ∧ Z.val ≤ W.val := by
  have sub : R ≤ (U.val ⊓ W.val).toSubgroup :=
    le_inf (L.contains _ U.property) (L.contains _ W.property)
  obtain ⟨Z,hZ,le⟩ := L.refine _ sub
  exact ⟨⟨Z,hZ⟩,le.trans inf_le_left,le.trans inf_le_right⟩

theorem refine_at (U W : L.good) (le : W.val ≤ U.val) (x : S.space U) :
    S.atR W ⟨x.val,S.smaller _ _ le x.property⟩ = S.atR U x := by
  rw [atR,LinearMap.comp_apply,S.compatible U W le]
  rfl

theorem same (U W : L.good) (x : S.space U) (y : S.space W) (e : x.val = y.val) :
    S.atR U x = S.atR W y := by
  obtain ⟨Z,hZ,hZ'⟩ := common U W
  rw [← S.refine_at U Z hZ,← S.refine_at W Z hZ']
  exact congrArg (S.atR Z) (Subtype.ext e)

theorem represents (x : X) : ∃! y : V (R.comap p) k,
    ∀ (U : L.good) (h : x ∈ S.space U), y = S.atR U ⟨x,h⟩ := by
  obtain ⟨U,h⟩ := S.cover x
  exact ⟨S.atR U ⟨x,h⟩,fun W hw => S.same _ _ _ _ rfl,fun _ hy => hy U h⟩

def project : X →ₗ[k] V (R.comap p) k where
  toFun x := (S.represents x).choose
  map_add' x y := by
    obtain ⟨U,hx⟩ := S.cover x
    obtain ⟨W,hy⟩ := S.cover y
    obtain ⟨Z,u,w⟩ := common U W
    have a := S.smaller U Z u hx
    have b := S.smaller W Z w hy
    rw [(S.represents _).choose_spec.1 Z ((S.space Z).add_mem a b),
      (S.represents x).choose_spec.1 Z a,(S.represents y).choose_spec.1 Z b]
    exact map_add (S.atR Z) ⟨x,a⟩ ⟨y,b⟩
  map_smul' c x := by
    obtain ⟨U,hx⟩ := S.cover x
    rw [(S.represents _).choose_spec.1 U ((S.space U).smul_mem c hx),
      (S.represents x).choose_spec.1 U hx]
    exact map_smul (S.atR U) c ⟨x,hx⟩

theorem project_at (U : L.good) (x : S.space U) : S.project x.val = S.atR U x :=
  (S.represents x.val).choose_spec.1 U x.property

variable [IsTopologicalGroup E] [TotallyDisconnectedSpace E] [IsTopologicalGroup A]

omit [IsTopologicalGroup A] in
theorem onto (dense : DenseRange j) (op : IsOpenMap p) (proper : IsProperMap p)
    (surj : Function.Surjective p) : Function.Surjective S.project := by
  intro f
  obtain ⟨U,hu,F,e⟩ := L.realize op proper surj f
  let u : L.good := ⟨U,hu⟩
  let x := S.extend u (onComponent j p U F)
  have eq : S.read u x = F := by
    apply discrete_injective dense (U.isOpen.preimage proper.continuous)
    exact (homs j p k (OrderDual.toDual U)).symm.injective (S.identity u (onComponent j p U F))
  exact ⟨x.val,(S.project_at u x).trans (by rw [atR,LinearMap.comp_apply,eq]; exact e)⟩

end ComponentStages
end
end ACSP.Levels
