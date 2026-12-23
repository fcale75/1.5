import ACSP.HurwitzLargeLower

/-! # Projecting the solutions onto the even module

A single solution with origin values (0,1) suffices. After subtracting
an appropriate multiple of its projection, any solution for the even
module is a coboundary. Lift the defining vector of this coboundary.
-/
namespace ACSP.Hurwitz.Large
open Words Presentation Module groupCohomology
noncomputable section

variable {k : Type} [Field k] {L W V : Rep.{0} k H}
    (p : W →ₗ[k] V) (eq : ∀ g x, p (W.ρ g x) = V.ρ g (p x))

include eq in
theorem natural (x : Gen → W) (w : FreeGroup Gen) :
    p (value W x w) = value V (p ∘ x) w := by
  induction w using FreeGroup.induction_on with
  | one => rw [value_one,value_one,map_zero]
  | of i => rw [value_letter,value_letter]; rfl
  | inv_of i ih => rw [value_inv,value_inv,map_neg,eq,ih]
  | mul u v hu hv => rw [value_mul,value_mul,map_add,eq,hu,hv]

def project : (stack W).ker →ₗ[k] (stack V).ker where
  toFun z := ⟨p ∘ z.val,by
    rw [LinearMap.mem_ker]
    funext i
    have t : value W z.val (words.get i) = 0 := congrFun (LinearMap.mem_ker.mp z.property) i
    change value V _ (words.get i) = _
    rw [← natural p eq,t,map_zero]
    rfl⟩
  map_add' x y := by
    apply Subtype.ext
    funext i
    exact map_add p (x.val i) (y.val i)
  map_smul' a z := by
    apply Subtype.ext
    funext i
    exact map_smul p a (z.val i)

theorem project_cob (w : W) :
    project p eq (cob W w) = cob V (p w) := by
  apply Subtype.ext
  funext i
  change p (W.ρ (PresentedGroup.of i) w - w) = V.ρ (PresentedGroup.of i) (p w) - p w
  rw [map_sub,eq]

theorem project_surjective (onto : Function.Surjective p) (e : V →ₗ[k] k)
    (detect : (differenceAtZero V e).ker = (cob V).range)
    (x : (stack W).ker) (zero : x.val false = 0) (unit : e (p (x.val true)) = 1) :
    Function.Surjective (project p eq) := by
  have hx : differenceAtZero V e (project p eq x) = 1 := by
    change e (p (x.val true)) - e (p (x.val false)) = 1
    rw [zero,unit,map_zero,map_zero,sub_zero]
  intro z
  let a := differenceAtZero V e z
  have mem : z - a • project p eq x ∈ (cob V).range := by
    rw [← detect,LinearMap.mem_ker,map_sub,map_smul,hx,smul_eq_mul,mul_one,sub_self]
  obtain ⟨v,hv⟩ := mem
  obtain ⟨w,rfl⟩ := onto v
  exact ⟨cob W w + a • x,by rw [map_add,map_smul,project_cob,hv,sub_add_cancel]⟩

theorem project_exact
    (j : L →ₗ[k] W) (act : ∀ g x, j (L.ρ g x) = W.ρ g (j x))
    (ker : p.ker = j.range) (all : stack L = 0) :
    (project p eq).ker = (project j act).range := by
  ext z
  constructor
  · intro hz
    have m (i : Gen) : z.val i ∈ j.range := by
      rw [← ker,LinearMap.mem_ker]
      exact congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp hz)) i
    choose x hx using (fun i => LinearMap.mem_range.mp (m i))
    have t : x ∈ (stack L).ker := by rw [all,LinearMap.ker_zero]; exact Submodule.mem_top
    exact ⟨⟨x,t⟩,Subtype.ext (funext hx)⟩
  rintro ⟨w,rfl⟩
  rw [LinearMap.mem_ker]
  apply Subtype.ext
  funext i
  exact LinearMap.mem_ker.mp (show j (w.val i) ∈ p.ker by rw [ker]; exact ⟨_,rfl⟩)

theorem project_injective (inj : Function.Injective p) :
    Function.Injective (project p eq) := by
  intro x y e
  apply Subtype.ext
  funext i
  exact inj (congrFun (congrArg Subtype.val e) i)

end
end ACSP.Hurwitz.Large
