import ACSP.MovingSign

/-! # Strong approximation and odd periods on the original class set -/
namespace ACSP.ClassSet
open DoubleCoset Module
noncomputable section
variable {A G T k : Type} [Group A] [Group G] [Group T] [Field k]
    {Γ U : Subgroup A} {Δ : Subgroup T} {e : T →* A} {i : G →* T}
local notation "X" => Classes Γ U → k
local notation "P" => pullClass Γ U k

theorem class_fixed_away [TopologicalSpace A] [IsTopologicalGroup A] [TopologicalSpace T]
    (ap : Approximation e i Δ Γ) (op : IsOpen (U : Set A)) (x : X)
    (fixed : ∀ g, action k (e.comp i) g (P x) = P x)
    (u : T) : translate k Γ U (e u) x = x := by
  funext c
  let a := c.out
  obtain ⟨t,ht⟩ := ap.normal a u
  have ct : Continuous (fun s => (a * e u)⁻¹ * (e s * a)) :=
    continuous_const.mul (ap.continuous.mul continuous_const)
  obtain ⟨s,hs,δ,hδ,g,rfl⟩ := ap.strong.inter_open_nonempty _ (op.preimage ct)
    ⟨t,by simp [ht]⟩
  obtain ⟨h,hh⟩ := ap.normal_p a g
  have eq : mk Γ U (a * e u) = mk Γ U (e (δ*i g)*a) :=
    DoubleCoset.eq.mpr ⟨1,Γ.one_mem,_,hs,by simp only [one_mul,mul_inv_cancel_left]⟩
  have drop : mk Γ U (e (δ*i g)*a) = mk Γ U (a * e (i h)) := by
    apply Eq.symm
    exact DoubleCoset.eq.mpr ⟨e δ,ap.rational δ hδ,1,U.one_mem,by rw [map_mul,mul_assoc,hh,mul_one]⟩
  have inv : x (mk Γ U (a * e (i h))) = x (mk Γ U a) := congrFun (fixed h) a
  change x (mk Γ U (a * e u)) = x c
  rw [eq,drop,inv,out_eq']

theorem fixed_of_invariant_difference [CharP k 2] {a : A}
    (ha : a ∈ Subgroup.normalizer (U : Set A)) {n : ℕ} (odd : Odd n) (hn : a^n ∈ U)
    (x : X) (fix : translate k Γ U a (translate k Γ U a x - x) = translate k Γ U a x - x) :
    translate k Γ U a x = x := by
  let L := translate k Γ U a
  let y := L x - x
  have all (m : ℕ) : (L^m) y = y := by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ',End.mul_apply,ih]; exact fix
  apply sub_eq_zero.mp
  funext c
  apply OddDivision.odd_period (fun m => (L^m) x c)
  · intro m
    have h := all m
    unfold y at h
    rw [map_sub,← End.mul_apply,← pow_succ] at h
    exact congrFun h c
  · exact ⟨n,odd,by rw [pow_zero,End.one_apply]; exact congrFun (translate_period ha hn x) c⟩

end
end ACSP.ClassSet
