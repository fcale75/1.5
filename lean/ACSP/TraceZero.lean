import ACSP.RegularSeries

/-!
# The trace-zero character inside the full tower

One can work directly with the vector extended from a component.
On each matrix block its prescribed action on the inverse image of
the trace-zero matrices already forces triviality at depth 2q+2.
Refinement to the intermediate subgroup and restriction back to
depth 2q+1 give a character of the full residue matrix space.
-/
namespace ACSP.Picard
open Matrix Shear Frequency
open scoped Matrix

variable {F k : Type*} [Field F] [Field k] {O : Subring F}
    {t : ℕ} [Fact t.Prime] {r : O →+* ZMod t} {ψ₀ : ZMod t → kˣ}

theorem full_matrix_character (plus : ∀ z w, ψ₀ (z+w) = ψ₀ z * ψ₀ w)
    (nt : ∃ z, ψ₀ z ≠ 1)
    (χ : Mat O → kˣ) (add : ∀ X Y, χ (X+Y) = χ X * χ Y)
    (given : ∀ X, trace (r.mapMatrix X) = 0 →
      χ X = ψ₀ (r (X 0 0) - r (X 1 1))) :
    ∃ c, ∀ X, χ X = ψ₀ (trace (diagonal (roots c) * r.mapMatrix X)) := by
  have same (X Y) (eq : r.mapMatrix X = r.mapMatrix Y) : χ X = χ Y := by
    have h : r.mapMatrix (X-Y) = 0 := by rw [map_sub,eq,sub_self]
    have zero (i : Fin 3) : r ((X-Y) i i) = 0 :=
      congrArg (fun A : Mat (ZMod t) => A i i) h
    have e := add (X-Y) Y
    rw [sub_add_cancel,given (X-Y) (by rw [h,trace_zero]),zero,zero,sub_zero,
      Duality.zero plus,one_mul] at e
    exact e
  let f := fun A : Mat (ZMod t) => χ (liftMatrix O A)
  have lin (A B) : f (A+B) = f A * f B := by
    unfold f
    rw [← add]
    apply same
    rw [reduce_lift,map_add,reduce_lift,reduce_lift]
  have law (A : Mat (ZMod t)) (tr : trace A = 0) : f A = ψ₀ (A 0 0 - A 1 1) := by
    unfold f
    rw [given _ (by rw [reduce_lift,tr])]
    change ψ₀ (r.mapMatrix (liftMatrix O A) 0 0 - r.mapMatrix (liftMatrix O A) 1 1) = _
    rw [reduce_lift]
  obtain ⟨c,hc⟩ := extend plus nt lin law
  exact ⟨c,fun X => (same X _ (reduce_lift r _).symm).trans (hc _)⟩

namespace Blocks
variable {G I : Type} {B V : Type*} [Group G] [CommGroup B]
    [AddCommGroup V] [Module k V] {P : Subgroup G}
    {q : ℕ} {π : O} (D : Blocks P (π^(q+1)) I (Fin 3) B)
    {ρ : G →* V ≃ₗ[k] V} {v : V}

def TraceZero (ψ₀ : ZMod t → kˣ) (r : O →+* ZMod t) (ρ : G →* V ≃ₗ[k] V) (v : V) : Prop :=
  ∀ i X, trace (r.mapMatrix X) = 0 →
    ρ (D.block i (π^q • X)).val v = (ψ₀ (r (X 0 0) - r (X 1 1)) : k) • v

variable [TopologicalSpace G] [IsTopologicalGroup P] [CompactSpace P]
    [TotallyDisconnectedSpace P] [Finite I] [IsAlgClosed k] [NeZero (2 : ZMod t)]

theorem from_trace_zero (red : r π = 0) (plus : ∀ z w, ψ₀ (z+w) = ψ₀ z * ψ₀ w)
    (nt : ∃ z, ψ₀ z ≠ 1)
    (orders : ∀ N : OpenNormalSubgroup P,
      (Nat.card (P ⧸ N.toOpenSubgroup.toSubgroup) : k) ≠ 0)
    (sm : ∀ x, IsLocallyConstant (fun g => ρ g x)) (nv : v ≠ 0)
    (given : D.TraceZero ψ₀ r ρ v) :
    ∃ (w : V) (d : I → Fin 3 → ZMod t), w ≠ 0 ∧ (∀ i, Function.Injective (d i)) ∧
      D.Highest ψ₀ r ρ w d := by
  let μ := ρ.comp P.subtype
  have deep (i : I) (X : Mat O) : μ (D.block i (π^(q+1) • X)) v = v := by
    have zero : r.mapMatrix (π • X) = 0 := by
      ext j l
      change r (π * X j l) = 0
      rw [map_mul,red,zero_mul]
    have step : π^(q+1) • X = π^q • π • X := by rw [pow_succ,mul_smul]
    have h := given i (π • X) (by rw [zero,trace_zero])
    rw [Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,map_mul,map_mul,red,
      zero_mul,zero_mul,sub_zero,Duality.zero plus,Units.val_one,one_smul] at h
    rw [step]
    exact h
  obtain ⟨θ,_,⟨w,nw,ew⟩,same⟩ := refine_character μ orders
    (fun x => (sm x).comp_continuous continuous_subtype_val) v nv
    (fun a c => D.equal_on deep (D.commute a c))
  choose c hc using fun i => full_matrix_character (r := r) plus nt
    (fun X => θ (D.block i (π^q • X)))
    (fun X Y => by rw [smul_add,D.char_add deep θ same])
    (fun X tr => same _ _ (given i X tr))
  refine ⟨w,fun i => roots (c i),nw,fun _ => distinct _,fun i X => ?_⟩
  have e := ew (D.block i (π^q • X))
  rw [hc] at e
  exact e

end Blocks
end ACSP.Picard
