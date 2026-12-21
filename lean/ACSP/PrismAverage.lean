import ACSP.PrismAction

/-!
# Averaging the prism over a compact normal subgroup

Translation by an element of N gives a cochain homotopy. Under the
ambient group W the translating element changes by conjugation.
Averaging makes the homotopy W-equivariant.
-/
namespace ACSP.Wild
variable {W : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    {N : Subgroup W} {k : Type*} [Field k] (A : Average N k)

def homotopy (f : List W → k) (xs : List W) :=
  A.integral (fun a => prism (a.val * ·) f xs)

omit [IsTopologicalGroup W] in
theorem integral_d (F : N → List W → k) (xs : List W) :
    d (fun l => A.integral (fun a => F a l)) xs = A.integral (fun a => d (F a) xs) := by
  induction xs generalizing F with
  | nil => exact (map_zero A.integral).symm
  | cons x xs ih =>
    have eq : (fun a => d (F a) (x :: xs)) = (fun a => F a xs) -
        (fun a => d (front x (F a)) xs) := rfl
    rw [eq,map_sub,d]
    exact congrArg (_ - ·) (ih (fun a => front x (F a)))

theorem smooth_prism (f : List W → k) (sm : Smooth f) (xs : List W) :
    IsLocallyConstant (fun a : N => prism (a.val * ·) f xs) := by
  let L := xs.map (fun w (_ : N) => w)
  have lc : ∀ l ∈ L, Continuous l := by
    intro l h
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp h
    exact continuous_const
  have ev (a : N) : evaluate L a = xs := by
    change ((xs.map (fun w (_ : N) => w)).map (fun l => l a)) = xs
    rw [List.map_map]
    exact List.map_id _
  simpa only [ev] using
    prism_smooth (fun a : N => a.val) continuous_subtype_val L lc f sm

variable [CompactSpace N]

theorem smooth_homotopy (f : List W → k) (sm : Smooth f) : Smooth (homotopy A f) := by
  intro X _ L lc
  let M := L.map (fun l (p : X × N) => l p.1)
  have cm : ∀ l ∈ M, Continuous l := by
    intro l h
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    exact (lc b hb).comp continuous_fst
  have h := prism_smooth (fun p : X × N => p.2.val)
    (continuous_subtype_val.comp continuous_snd) M cm f sm
  simpa only [M,evaluate,List.map_map,Function.comp_def,homotopy] using (curry h).comp A.integral

def Equivariant (χ : W →* kˣ) (f : List W → k) : Prop :=
  ∀ g : W, ∀ xs, f (xs.map (g * ·)) = (χ g : k) * f xs

variable [N.Normal] [TotallyDisconnectedSpace N]
    (orders : ∀ H : OpenNormalSubgroup N, (Nat.card (N ⧸ H.toOpenSubgroup.toSubgroup) : k) ≠ 0)

include orders in
theorem equivariant_homotopy (χ : W →* kˣ) (f : List W → k)
    (sm : Smooth f) (equiv : Equivariant χ f) : Equivariant χ (homotopy A f) := by
  intro g xs
  let e := MulAut.conjNormal (H := N) g
  have ct : Continuous e := by
    apply Continuous.subtype_mk
    exact (continuous_const.mul continuous_subtype_val).mul continuous_const
  let F := fun h : N => prism (h.val * ·) f (xs.map (g * ·))
  have eq : F ∘ e = (χ g : k) • (fun h : N => prism (h.val * ·) f xs) := by
    funext h
    have com (w : W) : g * (h.val * w) = (e h).val * (g*w) := by
      unfold e
      rw [MulAut.conjNormal_apply]
      group
    have law : f ∘ List.map (g * ·) = (χ g : k) • f := funext (equiv g)
    change prism ((e h).val * ·) f (xs.map (g * ·)) = _
    rw [← prism_map (u := (h.val * ·)) (p := (g * ·)) (v := ((e h).val * ·)) com,
      law,prism_smul]
    rfl
  change A.integral F = (χ g : k) * _
  rw [← A.automorphism orders e ct (f := F) (smooth_prism f sm _),eq,map_smul]
  rfl

end ACSP.Wild
