import ACSP.TranslatedBall
import ACSP.RecurrentBall

/-!
# The two marked balls in Lemma 4.13

The second space satisfies the relations of a single ball with
parameter exactly c Q det(B) when the first parameter is c.
-/
namespace ACSP.Balls
open Sp.Line Matrix
noncomputable section
section
variable {P k T : Type} [Field P] [Field k] [Group T] [TopologicalSpace P]
    [IsTopologicalRing P] [CharZero P] [LocallyCompactSpace P] [T2Space P]
    [TotallyDisconnectedSpace P] {p : SL P → SL P}
    {W Z U : Submodule k (T → k)}

def Marked (D : Local k T P) (c : P) (W : Submodule k (T → k)) : Prop :=
  let _ := D.d.compact
  ∃ hc : c ≠ 0, c ∈ D.d.O ∧ c⁻¹ ∈ D.d.O ∧ ∃ M : Sp.ThreeVariables D.ψ c,
    W ≤ relations D.i (M.unary D.d hc D.axis) (ball k D.d.O D.cl)

theorem Marked.unit {D : Local k T P} {c : P} (h : Marked D c W) :
    ∃ U, UnitBall D.i D.a D.axis D.d D.cl U ∧ W ≤ U := by
  obtain ⟨nc,hc,hi,M,le⟩ := h
  exact ⟨_,⟨c,nc,hc,hi,M,rfl⟩,le⟩

end

variable {P k T : Type} [NontriviallyNormedField P] [Field k] [Group T] [CharZero P]
    [ProperSpace P] [TotallyDisconnectedSpace P] {W Z U : Submodule k (T → k)}
    [CharP k 2] {p : SL P → SL P}

theorem two_parameters (D : Local k T P)
    (H : UnitBall D.i D.a D.axis D.d D.cl U) (le : W ≤ U)
    (θ : T ≃* T) (comm : ∀ g, θ (D.i g) = D.i (p g))
    (B : (Matrix (Fin 2) (Fin 2) P)ˣ)
    (conj : ∀ g, (p g).val * B.val = B.val * g.val)
    (integral : ∀ i j, B.val i j ∈ D.d.O) (det : B.val.det ∈ D.d.O)
    (inv : B.val.det⁻¹ ∈ D.d.O)
    (Q : ℕ) (nq : (Q:P) ≠ 0) (iq : (Q:P)⁻¹ ∈ D.d.O)
    (α : k ≃+* k) (coeff : ∀ x, α x = x^Q)
    (tw : ∀ z ∈ Z, ∃ w ∈ W, z = fun t => w (θ t)^Q) :
    ∃ c, Marked D c W ∧ Marked D (c*((Q:P)*B.val.det)) Z := by
  let _ := D.d.compact
  obtain ⟨c,nc,hc,hci,M,rfl⟩ := H
  have ds := ((Matrix.isUnit_iff_isUnit_det B.val).mp B.isUnit).ne_zero
  let s := Units.mk0 B.val.det ds
  obtain ⟨h,mem,comp⟩ := factor_integral s inv B rfl integral conj
  let c' := c*((Q:P)*B.val.det)
  have nc' : c' ≠ 0 := mul_ne_zero nc (mul_ne_zero nq ds)
  have hc' : c' ∈ D.d.O := D.d.O.mul_mem hc (D.d.O.mul_mem (by simp) det)
  have hi' : c'⁻¹ ∈ D.d.O := by
    unfold c'
    rw [_root_.mul_inv_rev,_root_.mul_inv_rev]
    exact D.d.O.mul_mem (D.d.O.mul_mem inv iq) hci
  let N := D.three c' nc'
  let y := ball k D.d.O D.cl
  have fix := M.integral_fixed D.d nc D.axis D.cl D.triv D.half hc hci
    ((integralMatrices D.d.O).inv_mem mem)
  refine ⟨c,⟨nc,hc,hci,M,le⟩,nc',hc',hi',N,?_⟩
  intro z hz
  obtain ⟨w,hw,rfl⟩ := tw z hz
  let ev := (Axis.space k P false).subtype
  have trans := transported (le hw) ev Subtype.val_injective θ p comm α h⁻¹
  have e : (fun g x => α (ev (M.unary D.d nc D.axis (h⁻¹*p g) y) x)) =
      fun g x => ev (N.unary D.d nc' D.axis g y) x := by
    funext g x
    rw [comp,map_mul,LinearEquiv.mul_apply,fix]
    exact M.translated N D.d nc nc' D.axis D.cl D.triv D.half hc hci hc' hi'
      s det inv Q rfl α coeff g x
  apply Coeff.relations ev
  simp_rw [← coeff]
  rw [← e]
  exact trans

end
end ACSP.Balls

