import ACSP.WeilOrbitSum

/-!
# Normalized intertwiners

Choose the image of the integral ball to be the sum of its
transformed orbit. The resulting intertwiner commutes with
reflection. It preserves evaluation at zero on every even
function, a condition stable under composition.
-/
namespace ACSP.Sp.Parameter
open Matrix Weil
noncomputable section
variable {k I P : Type} [Field k] [NontriviallyNormedField P] [CharZero P]
    [Fintype I] [DecidableEq I] {ψ : Multiplicative P →* kˣ}
    {lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a))}
    {O : Subring P} {φ : Test k I P}

structure Normalized (lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a)))
    (g : GroupSp I P) (T : Test k I P →ₗ[k] Test k I P) : Prop where
  intertwine : Theta.Intertwines (op lc) (translated lc g) T
  commute : ∀ f, reflect (T f) = T (reflect f)
  origin : ∀ f, reflect f = f → (T f).val 0 = f.val 0

structure Datum (O : Subring P) (lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a)))
    (φ : Test k I P) : Prop where
  nt : ∃ t, ψ (.ofAdd t) ≠ 1
  sd : SelfDual O ψ
  half : (2:P)⁻¹ ∈ O
  ball : Ball O φ

variable {g h : GroupSp I P} {T V : Test k I P →ₗ[k] Test k I P}

omit [CharZero P] in
theorem Normalized.comp (t : Normalized lc g T) (v : Normalized lc h V) :
    Normalized lc (g*h) (T.comp V) := by
  constructor
  · intro m f
    rw [LinearMap.comp_apply,v.intertwine,translated,t.intertwine,translated,translated,
      act_mul,LinearMap.comp_apply]
  · intro f
    rw [LinearMap.comp_apply,t.commute,v.commute,LinearMap.comp_apply]
  · intro f hf
    rw [LinearMap.comp_apply,t.origin _ (by rw [v.commute,hf]),v.origin f hf]

omit [CharZero P] [DecidableEq I] in
theorem reflect_shift (m : Vec I P) (y : Test k I P) :
    reflect (op lc m y) = op lc (-m) (reflect y) := by
  simpa only [neg_neg,op] using reflect_op (lc := lc) (-m) 0 y

namespace Datum
variable (D : Datum O lc φ)
include D

theorem cyclic_ball : Theta.Cyclic (op lc) φ :=
  cyclic lc D.nt (fun h => zero_ne_one (h ▸ D.ball.one))

omit [CharZero P] [Fintype I] [DecidableEq I] in
theorem even_ball : reflect φ = φ :=
  Subtype.ext (funext fun x => (reflect_val φ x).trans (D.ball.reflect x))

theorem commutes (int : Theta.Intertwines (op lc) (translated lc g) T)
    (even : reflect (T φ) = T φ) (f : Test k I P) : reflect (T f) = T (reflect f) := by
  have e : reflect.comp T = T.comp reflect := by
    apply LinearMap.ext_on_range D.cyclic_ball
    intro m
    simp only [LinearMap.comp_apply,reflect_shift,D.even_ball]
    rw [int,int,reflect_twisted,even]
  exact LinearMap.congr_fun e f

theorem id_of_normal (t : Normalized lc 1 T) : T = LinearMap.id := by
  have fix : Theta.Fixed (lattice O) (op lc) (T φ) := by
    intro m hm
    have e := t.intertwine m φ
    rw [D.sd.fixed lc D.half D.ball m hm,translated,act_one] at e
    exact e.symm
  have ball := D.sd.characterize (T φ) ((t.origin _ D.even_ball).trans D.ball.one) fix
  have e : T φ = φ := by
    apply Subtype.ext
    funext x
    by_cases p : ∀ i, x i ∈ O
    · rw [ball.1 _ p,D.ball.1 _ p]
    rw [ball.2 _ p,D.ball.2 _ p]
  apply LinearMap.ext_on_range D.cyclic_ball
  intro m
  dsimp only [LinearMap.id_apply]
  rw [t.intertwine,translated,act_one,e]

variable [CharP k 2]

theorem exists_map (i : I) (g : GroupSp I P) :
    ∃ T : Test k I P →ₗ[k] Test k I P, Normalized lc g T := by
  obtain ⟨y,hy,even,one⟩ := transformed_ball D.ball i D.sd D.half lc g
  obtain ⟨T,⟨e,int⟩,_⟩ := D.sd.intertwiner lc D.half D.ball D.nt (translated_law lc g) hy
  have comm := D.commutes int (by rw [e,even])
  refine ⟨T,int,comm,?_⟩
  intro f hf
  have h (x : I → P) : f.val (-x) = f.val x := by rw [← reflect_val,hf]
  obtain ⟨z,hz⟩ := trace_zero lc D.nt (f - f.val 0 • φ)
    (fun x => by simp [h,D.ball.reflect]) (by simp [D.ball.one])
  have q : (T (traceMap z)).val 0 = 0 := by
    rw [traceMap,LinearMap.add_apply,LinearMap.id_apply,map_add,← comm,
      Submodule.coe_add,Pi.add_apply,reflect_val,neg_zero,CharTwo.add_self_eq_zero]
  rw [hz,map_sub,map_smul,e,Submodule.coe_sub,Pi.sub_apply,Submodule.coe_smul_of_tower,
    Pi.smul_apply,smul_eq_mul,one,mul_one,sub_eq_zero] at q
  exact q

end Datum
end
end ACSP.Sp.Parameter
