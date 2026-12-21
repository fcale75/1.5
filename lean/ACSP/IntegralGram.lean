import ACSP.ShortCover
import Mathlib.LinearAlgebra.Span.Basic

/-! # Integral generating tuples with the same Gram matrix -/
namespace ACSP.Arithmetic.ShortCover
open Set
noncomputable section
variable {L A T : Type} [AddCommGroup L] [AddCommGroup A]
    (B : L →ₗ[ℤ] L →ₗ[ℤ] A) (reg : Function.Injective B)
    {u v : T → L} (hu : Submodule.span ℤ (range u) = ⊤)
    (hv : Submodule.span ℤ (range v) = ⊤)
    (eq : ∀ i j, B (u i) (u j) = B (v i) (v j))

include reg hu hv eq in
theorem match_left : ∃ f : L →ₗ[ℤ] L, (∀ i, f (u i) = v i) ∧
    ∀ x y, B (f x) (f y) = B x y := by
  have ex (x : L) : ∃ y, ∀ i, B y (v i) = B x (u i) := by
    have h : x ∈ Submodule.span ℤ (range u) := hu.symm ▸ Submodule.mem_top
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact ⟨v i,fun j => (eq i j).symm⟩
    | zero => exact ⟨0,by simp⟩
    | add x y _ _ a b =>
      obtain ⟨z,hz⟩ := a
      obtain ⟨w,hw⟩ := b
      exact ⟨z+w,fun i => by simp [hz,hw]⟩
    | smul n x _ a =>
      obtain ⟨z,hz⟩ := a
      exact ⟨n • z,fun i => by simp [hz]⟩
  choose f hf using ex
  let g : L →ₗ[ℤ] L :=
    { toFun := f
      map_add' := fun x y => reg (LinearMap.ext_on_range hv (fun i => by simp [hf]))
      map_smul' := fun n x => reg (LinearMap.ext_on_range hv (fun i => by simp [hf])) }
  have gen (i) : g (u i) = v i := reg (LinearMap.ext_on_range hv (fun j => (hf _ j).trans (eq i j)))
  refine ⟨g,gen,fun x y => ?_⟩
  have h : (B (g x)).comp g = B x := LinearMap.ext_on_range hu (fun i => by
    rw [LinearMap.comp_apply,gen]; exact hf x i)
  exact LinearMap.congr_fun h y

def isometries (B : L →ₗ[ℤ] L →ₗ[ℤ] A) : Subgroup (L ≃ₗ[ℤ] L) where
  carrier := {g | ∀ x y, B (g x) (g y) = B x y}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb x y := (ha (b x) (b y)).trans (hb x y)
  inv_mem' {a} ha x y := by change B (a.symm x) (a.symm y) = B x y; simpa using (ha (a.symm x) (a.symm y)).symm

include reg hu hv eq in
theorem match_gram : ∃ g : isometries B, ∀ i, g.val (u i) = v i := by
  obtain ⟨f,hf,p⟩ := match_left B reg hu hv eq
  obtain ⟨g,hg,_⟩ := match_left B reg hv hu (fun i j => (eq i j).symm)
  have a : f.comp g = LinearMap.id := LinearMap.ext_on_range hv (fun i => by simp [hf,hg])
  have b : g.comp f = LinearMap.id := LinearMap.ext_on_range hu (fun i => by simp [hf,hg])
  exact ⟨⟨LinearEquiv.ofLinearMap f g a b,p⟩,hf⟩

def tuples (L T : Type) [AddCommGroup L] := {u : T → L // Submodule.span ℤ (range u) = ⊤}

instance tupleAction : MulAction (isometries B) (tuples L T) where
  smul g u := ⟨g.val ∘ u.val,by
    rw [Set.range_comp]
    change Submodule.span ℤ (g.val.toLinearMap '' Set.range u.val) = ⊤
    rw [← LinearMap.map_span g.val.toLinearMap,u.property,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr g.val.surjective⟩
  one_smul u := rfl
  mul_smul _ _ _ := rfl

theorem tuple_free (g h : isometries B) (u : tuples L T) (e : g • u = h • u) : g = h := by
  apply Subtype.ext
  have a : g.val.toLinearMap = h.val.toLinearMap := LinearMap.ext_on_range u.property
    (fun i => congrArg (fun v : tuples L T => v.val i) e)
  exact LinearEquiv.ext (fun x => LinearMap.congr_fun a x)

def both (p : tuples L T × tuples L T) := Sum.elim p.1.val p.2.val

theorem generate_both (p : tuples L T × tuples L T) :
    Submodule.span ℤ (Set.range (both p)) = ⊤ := by
  apply top_unique
  rw [← p.1.property]
  apply Submodule.span_mono
  rintro x ⟨j,rfl⟩
  exact ⟨Sum.inl j,rfl⟩

def key (p : tuples L T × tuples L T) := fun i j => B (both p i) (both p j)

include reg in
theorem gram_finite [Finite T] {X : Type} [TopologicalSpace X] [ConnectedSpace X]
    (U : tuples L T → Set X) (op : ∀ u, IsOpen (U u)) (cover : ∀ x, ∃ u, x ∈ U u)
    (stable : ∀ (g : isometries B) u, (U u).Nonempty → (U (g • u)).Nonempty)
    (bound : ∃ s : Set A, s.Finite ∧ ∀ p : tuples L T × tuples L T,
      (U p.1 ∩ U p.2).Nonempty → ∀ i j, key B p i j ∈ s) : Group.FG (isometries B) := by
  apply gram_cover U op cover stable (tuple_free B) (key B)
  · intro g v
    funext i j
    cases i <;> cases j <;> exact g.property _ _
  · intro u₁ u₂ v₁ v₂ h
    obtain ⟨g,hg⟩ := match_gram B reg (generate_both (u₁,u₂)) (generate_both (v₁,v₂))
      (fun i j => congrFun (congrFun h i) j)
    exact ⟨g,Subtype.ext (funext (fun i => hg (.inl i))),
      Subtype.ext (funext (fun i => hg (.inr i)))⟩
  obtain ⟨s,fs,h⟩ := bound
  apply (Set.Finite.pi' (fun _ : T ⊕ T => Set.Finite.pi' (fun _ : T ⊕ T => fs))).subset
  rintro _ ⟨p,hp,rfl⟩ i j
  exact h p hp i j

end
end ACSP.Arithmetic.ShortCover
