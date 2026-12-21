import ACSP.OverCompact

/-!
# Descent preserves the prescribed eigencharacter

If the character is trivial on the new level, its extension by
normalized transfer is unique. Comparing the two extensions after
conjugation proves equivariance for all lifts simultaneously.
-/
namespace ACSP.Levels
open Kernel Filter Topology Frequency
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous

variable {E A L k : Type*} [Group E] [Group A] [Group L] [Field k] [TopologicalSpace E]
    {p : E →* A} {K : Subgroup A} {ι : L →* A} {χ : L →* kˣ}

def CharacterAt (p : E →* A) (K : Subgroup A) (ι : L →* A) (χ : L →* kˣ)
    (F : V (K.comap p) k) : Prop :=
  ∀ l : L, ∀ g : E, p g = ι l → ∀ x y : K.comap p,
    y.val = g⁻¹ * x.val * g → F.val y = (χ l : k) * F.val x

variable [IsTopologicalGroup E] (onto : Function.Surjective p)

theorem on_lift {f : V p.ker k} (eig : Eigen ((adelicV k onto (ker_inner p)).comp ι) χ f)
    (l : L) (g : E) (e : p g = ι l) (x y : p.ker) (conj : y.val = g⁻¹ * x.val * g) :
    f.val y = (χ l : k) * f.val x := by
  have h := eig l
  rw [MonoidHom.comp_apply,← e,adelicV_apply] at h
  have eq : y = g⁻¹ • x := by
    apply Subtype.ext
    change y.val = g⁻¹ * x.val * (g⁻¹)⁻¹
    rw [inv_inv,conj]
  rw [eq,← onV_apply,h]
  rfl

def translate (F : V (K.comap p) k) (g : E) (norm : ∀ a ∈ K, (p g)⁻¹ * a * p g ∈ K) :
    V (K.comap p) k := by
  let c : K.comap p → K.comap p := fun x => ⟨g⁻¹ * x.val * g,by
    change p _ ∈ K
    rw [map_mul,map_mul,map_inv]
    exact norm _ x.property⟩
  refine ⟨fun x => F.val (c x),?_,F.property.2.comp_continuous
    (((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _)⟩
  intro x y
  have e : c (x*y) = c x * c y := by
    apply Subtype.ext
    change g⁻¹ * (x.val*y.val) * g = g⁻¹ * x.val * g * (g⁻¹ * y.val * g)
    group
  simp only [e,F.property.1]

variable [TopologicalSpace A] {t : ℕ} (op : IsOpenMap p) (tk : (t:k) ≠ 0)
    (lim : ∀ a : K, Tendsto (fun n : ℕ => a^(t^n)) atTop (𝓝 1))
    (norm : ∀ l : L, ∀ a ∈ K, (ι l)⁻¹ * a * ι l ∈ K)
    {f : V p.ker k} (eig : Eigen ((adelicV k onto (ker_inner p)).comp ι) χ f)

include op tk lim norm eig in
theorem character_at (F : V (K.comap p) k)
    (agree : ∀ y : K.comap p, ∀ x : p.ker, y.val = x.val → F.val y = f.val x) :
    CharacterAt p K ι χ F := by
  intro l g e x y conj
  have hg : ∀ a ∈ K, (p g)⁻¹ * a * p g ∈ K := by rw [e]; exact norm l
  have eq : translate F g hg = (χ l : k) • F := by
    apply unique_at (over_open op K) tk lim
    intro z
    let u := below p K z
    let w : K.comap p := ⟨g⁻¹ * z.val.val * g,by
      change p _ ∈ K
      rw [map_mul,map_mul,map_inv]
      exact hg _ z.val.property⟩
    let v : p.ker := ⟨w.val,by
      change p (g⁻¹ * u.val * g) = 1
      rw [map_mul,map_mul,map_inv,MonoidHom.mem_ker.mp u.property,mul_one,inv_mul_cancel]⟩
    change F.val w = (χ l : k) * F.val z.val
    rw [agree w v rfl,agree z.val u rfl,on_lift onto eig l g e u v rfl]
  have h := congrArg (fun a : V (K.comap p) k => a.val x) eq
  exact (congrArg F.val (Subtype.ext conj)).trans h

variable [IsTopologicalGroup A] [TotallyDisconnectedSpace E] [TotallyDisconnectedSpace A]
    [CompactSpace K]

include op tk lim norm eig in
theorem descend (proper : IsProperMap p)
    (small : ∀ a ∈ K, ∃ l, ι l = a ∧ χ l = 1) (nf : f ≠ 0) :
    ∃ F : V (K.comap p) k, F ≠ 0 ∧ CharacterAt p K ι χ F := by
  have inv (g : E) (hg : p g ∈ K) (x y : p.ker) (eq : y.val = g*x.val*g⁻¹) :
      f.val y = f.val x := by
    obtain ⟨l,e,one⟩ := small _ (K.inv_mem hg)
    have h := on_lift onto eig l g⁻¹ (by rw [map_inv,e]) x y (by rw [inv_inv,eq])
    rwa [one,Units.val_one,one_mul] at h
  obtain ⟨F,hF⟩ := over_invariant proper onto op tk lim f inv
  refine ⟨F,fun z => nf ?_,character_at onto op tk lim norm eig F hF⟩
  apply Subtype.ext
  funext x
  obtain ⟨a,rfl⟩ := below_onto p K x
  exact (hF a.val (below p K a) rfl).symm.trans (congrArg (fun F => F.val a.val) z)

end ACSP.Levels
