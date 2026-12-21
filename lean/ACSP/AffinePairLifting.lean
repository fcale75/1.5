import ACSP.AffinePairInduction

/-! # Correcting two local lifts by a section on each side -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TopCat Opposite TopCat.Presheaf
noncomputable section
variable {X : Scheme.{0}} {U V W : X.Opens}
variable {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X)}

def pairExact (F : TopCat.Sheaf AddCommGrpCat.{0} X) (V W : X.Opens) : Prop :=
  ∀ x : F.obj.obj (op (V ⊓ W)), ∃ (v : F.obj.obj (op V)) (w : F.obj.obj (op W)),
    v |_ (V ⊓ W) - w |_ (V ⊓ W) = x

def affinePairs (F : TopCat.Sheaf AddCommGrpCat.{0} X) : Prop :=
  ∀ V : X.Opens, IsAffineOpen V → ∀ f g : Γ(X,V),
    V ≤ X.basicOpen f ⊔ X.basicOpen g → pairExact F (X.basicOpen f) (X.basicOpen g)

theorem pair_glue {F : TopCat.Sheaf AddCommGrpCat.{0} X} (v : V ≤ U) (w : W ≤ U) (cov : U ≤ V ⊔ W)
    (a : F.obj.obj (op V)) (b : F.obj.obj (op W)) (h : a |_ (V ⊓ W) = b |_ (V ⊓ W)) :
    ∃ t : F.obj.obj (op U), (t |_ V) = a ∧ (t |_ W) = b := by
  let O : Fin 2 → X.Opens := ![V,W]
  let s : ∀ i, F.obj.obj (op (O i))
    | 0 => a
    | 1 => b
  have le : ∀ i, O i ≤ U := Fin.forall_fin_two.mpr ⟨v,w⟩
  have c : U ≤ iSup O := cov.trans (sup_le (le_iSup O 0) (le_iSup O 1))
  have eq : IsCompatible F.obj O s := by
    simp only [IsCompatible,Fin.forall_fin_two]
    refine ⟨⟨rfl,h⟩,Eq.symm ?_,rfl⟩
    apply_fun (fun x => restrictOpen x (W ⊓ V) (le_of_eq (inf_comm _ _))) at h
    rw [restrict_restrict,restrict_restrict] at h
    exact h
  obtain ⟨t,ht,_⟩ := F.existsUnique_gluing' O U (fun i => homOfLE (le i)) c s eq
  exact ⟨t,ht 0,ht 1⟩

set_option maxHeartbeats 1500000 in
theorem pair_lift (ex : S.ShortExact) (h : pairExact S.X₁ V W)
    (v : V ≤ U) (w : W ≤ U) (cov : U ≤ V ⊔ W) (x : S.X₃.obj.obj (op U))
    (a : S.X₂.obj.obj (op V)) (b : S.X₂.obj.obj (op W))
    (ha : S.g.hom.app (op V) a = x |_ V) (hb : S.g.hom.app (op W) b = x |_ W) :
    ∃ t : S.X₂.obj.obj (op U), S.g.hom.app (op U) t = x := by
  let z : S.X₂.obj.obj (op (V ⊓ W)) := a |_ (V ⊓ W) - b |_ (V ⊓ W)
  have hz : S.g.hom.app (op (V ⊓ W)) z = 0 := by
    simp [z,map_restrict,ha,hb,restrict_restrict]
  obtain ⟨y,hy⟩ := TopCat.Sheaf.sections_exact_of_left_exact ex.1 ex.2 z hz
  obtain ⟨r,s,rs⟩ := h y
  let a' := a - S.f.hom.app (op V) r
  let b' := b - S.f.hom.app (op W) s
  have same : a' |_ (V ⊓ W) = b' |_ (V ⊓ W) := by
    have e := congrArg (S.f.hom.app (op (V ⊓ W))) rs
    rw [map_sub,map_restrict,map_restrict,hy] at e
    unfold a' b'
    unfold restrictOpen TopCat.Presheaf.restrict
    rw [map_sub,map_sub]
    unfold z restrictOpen TopCat.Presheaf.restrict at e
    apply sub_eq_zero.mp
    rw [sub_sub_sub_comm,← e,sub_self]
  obtain ⟨t,ta,tb⟩ := pair_glue (F := S.X₂) v w cov a' b' same
  have zero (D : X.Opens) (d : S.X₁.obj.obj (op D)) : S.g.hom.app (op D) (S.f.hom.app (op D) d) = 0 := by
    change (S.f ≫ S.g).hom.app (op D) d = 0
    rw [S.zero]
    rfl
  refine ⟨t,S.X₃.eq_of_locally_eq₂ (homOfLE v) (homOfLE w) cov _ _ ?_ ?_⟩
  · change (S.g.hom.app _ t) |_ V = x |_ V
    rw [← map_restrict,ta]
    simp [a',zero,ha]
  · change (S.g.hom.app _ t) |_ W = x |_ W
    rw [← map_restrict,tb]
    simp [b',zero,hb]

end
end ACSP.Inversion.ProjectivePair.Cech

