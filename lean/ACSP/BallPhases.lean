import ACSP.BinaryPhases

/-!
# The determinant factor in Lemma 4.13

Let B be the local matrix of the conjugating quaternion, of
determinant a. The matrix diag(a,1) B⁻¹ lies in SL₂. Applying
this fixed change to the evaluation map gives the full translated
model the shear parameter a times the original parameter. This
argument does not require B to fix the marked vector.
-/
namespace ACSP.Balls
open Sp.Line Axis Matrix
noncomputable section
variable {P k T : Type} [Field P] [Field k] [Group T] {i : SL P →* T}
    {a : P} {p : SL P → SL P}

theorem adjust (B : (Matrix (Fin 2) (Fin 2) P)ˣ) (det : B.val.det = a)
    (conj : ∀ g, (p g).val * B.val = B.val * g.val) :
    ∃ u : SL P, ∀ r g, u * p (n r*g) = n (a*r) * (u*p g) := by
  let D := !![a, (0:P); 0, 1]
  have d : D.det = a := by simp [D,det_fin_two]
  let u : SL P := ⟨D * B.inv,by
    rw [det_mul,d,← det,← det_mul,B.val_inv,det_one]⟩
  have e (g : SL P) : (u*p g).val * B.val = D * g.val := by
    change D * B.inv * (p g).val * B.val = _
    rw [mul_assoc,conj,← mul_assoc,mul_assoc D B.inv,B.inv_val,mul_one]
  have diag (r : P) : D * (n r).val = (n (a*r)).val * D := by
    simp [D,n]
  refine ⟨u,fun r g => Subtype.ext ?_⟩
  apply B.isUnit.mul_left_inj.mp
  rw [e,Matrix.SpecialLinearGroup.coe_mul (n (a*r)),mul_assoc,e,
    Matrix.SpecialLinearGroup.coe_mul,← mul_assoc,diag,mul_assoc]

variable [TopologicalSpace P] [IsTopologicalRing P] [CharZero P]
    [LocallyCompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    {ψ : P → kˣ} {b : SL P →* Sp.GroupSp (Fin 3) P}
    {d : Sp.CharacterData ψ} {cl : IsClopen (d.O : Set P)}
    {ha : Sp.ActsOnPair 2 b} {U : Submodule k (T → k)}

theorem UnitBall.phases (H : UnitBall i b ha d cl U)
    (θ : T ≃* T) (comm : ∀ g, θ (i g) = i (p g))
    (B : (Matrix (Fin 2) (Fin 2) P)ˣ) (det : B.val.det = a)
    (conj : ∀ g, (p g).val * B.val = B.val * g.val)
    (Q : ℕ) (α : k ≃+* k) (coeff : ∀ x, α x = x^Q) :
    ∃ c ∈ d.O, c ≠ 0 ∧ c⁻¹ ∈ d.O ∧ ∃ R S : SL P → P → k,
      Phase ψ c R ∧ Phase ψ (c*((Q:P)*a)) S ∧
      (∀ z ∈ U, Coeff i R z) ∧ (∀ z ∈ U, Coeff i S (fun t => z (θ t)^Q)) := by
  let _ := d.compact
  obtain ⟨c,nc,hc,hci,M,rfl⟩ := H
  obtain ⟨u,adj⟩ := adjust B det conj
  let ω := M.unary d nc ha
  let v := ball k d.O cl
  let R := fun g => (ω g v).val
  have ph : Phase ψ c R := by
    refine ⟨fun g => (ω g v).property.2.1,?_⟩
    intro r g x
    unfold R
    rw [map_mul,LinearEquiv.mul_apply]
    exact M.unary_upper d nc ha r _ x
  refine ⟨c,hc,nc,hci,R,fun g x => α (R (u*p g) x),ph,?_,?_,?_⟩
  · rw [← mul_assoc]
    exact ph.twist d p u adj Q α coeff
  · intro z hz
    exact coefficients hz (space k P false).subtype (space k P false).injective_subtype
  · intro z hz
    simp_rw [← coeff]
    exact transported hz (space k P false).subtype (space k P false).injective_subtype θ p comm α u

end
end ACSP.Balls
