import ACSP.WeilTransport
import ACSP.InvariantKernels

/-!
# A rank-one frequency gives a Schrödinger quotient

The translates of a frequency functional give a nonzero map into
the Schwartz space. Cyclicity of every nonzero function gives
surjectivity. On every map of this kind the rank bound determines
the action of the upper shears.
-/
namespace ACSP.Sp.Jacobi
open Matrix Shear Weil Frequency Slices Intertwining
open scoped Matrix
noncomputable section
variable {P k V : Type} [NontriviallyNormedField P] [CharZero P] [Field k]
    [AddCommGroup V] [Module k V] {ψ : P → kˣ} {O : Subring P}
    {D : CharacterData ψ} {ρ : GroupSp (Fin 3) P →* V ≃ₗ[k] V} {c : Pˣ}

abbrev Compatible (ρ : GroupSp (Fin 3) P →* V ≃ₗ[k] V) (D : CharacterData ψ)
    (c : Pˣ) (f : V →ₗ[k] S k P) :=
  Respects (fun q : Four P × P => ρ (element q.1 q.2))
    (fun q => schrodinger D.lc c.val q.1 q.2) f

theorem onto (A : Parameter.Base O ψ) {f : V →ₗ[k] S k P}
    (resp : Compatible ρ D c f) {x : V} (ne : f x ≠ 0) : Function.Surjective f := by
  refine LinearMap.range_eq_top.mp (top_unique ?_)
  have cy := Parameter.cyclic (I := Fin 2) (A.lc (2*c.val)) (A.nt (mul_ne_zero two_ne_zero c.ne_zero)) ne
  rw [← show Submodule.span k (Set.range fun m => Parameter.op (I := Fin 2) (A.lc (2*c.val)) m (f x)) = ⊤ from cy]
  apply Submodule.span_le.mpr
  rintro _ ⟨m,rfl⟩
  refine ⟨ρ (element m 0) x,?_⟩
  have e : f (ρ (element m 0) x) = schrodinger D.lc c.val m 0 (f x) := resp (m,0) x
  rw [e,A.compare D.lc c,zero_div]

theorem respects {u : Space P} {l : V →ₗ[k] k} (hl : Functional D.add ρ l c.val u.val)
    (f : V →ₗ[k] S k P) (eq : ∀ x, Schwartz.evaluate (coordinates P) (f x) = onSlice ρ l u x) :
    Compatible ρ D c f := by
  refine onSlice_respects D.add ρ l one_ne_zero (u := u) (c := c.val) hl
    (Schwartz.evaluate (coordinates P)) (Schwartz.injective _)
    (fun q : Four P × P => element q.1 q.2) (fun q => schrodinger D.lc c.val q.1 q.2) ?_ f eq
  rintro ⟨v,t⟩ z
  refine ⟨shift v z,block v t,symmetric v t,?_,fun y => ?_⟩
  · exact congrArg (fun B => upper (block v t) (symmetric v t) * levi B) (translation_eq v z)
  rw [phase_trace]
  exact on_slice D.lc c.val v t y z

theorem quotient (R : SmallRank D ρ) (A : Parameter.Base O ψ)
    {x : V} (occ : freq D.add ρ (point c.val (first P)) x) :
    ∃ f : V →ₗ[k] S k P, Compatible ρ D c f ∧ Function.Surjective f := by
  obtain ⟨l,nz,hl⟩ := (functional _ _ _).mp occ
  let u : Space P := basePoint P
  change Functional D.add ρ l c.val u.val at hl
  let _ := D.compact
  obtain ⟨f,eq⟩ := lift_schwartz (k := k) (Y := S k P) (T := Space P) (Schwartz.evaluate (coordinates P))
    (Schwartz.injective _) (Schwartz.onto _) (onSlice ρ l u)
    (fun y => onSlice_lc ρ l u y (R.smooth y))
    (fun y => onSlice_compact (u := u) (c := c.val) D.add ρ l D.O D.valuation D.conductor D.nz D.lim
      one_ne_zero c.ne_zero hl y (R.smooth y))
  have resp := respects (ρ := ρ) (D := D) (c := c) (u := u) (l := l) hl f eq
  have ne : f x ≠ 0 := by
    intro z
    apply nz
    rw [← at_start ρ l u x,← eq,z,map_zero]
    rfl
  exact ⟨f,resp,onto A resp ne⟩

variable [IsAlgClosed k]

theorem upper_formula (R : SmallRank D ρ) {f : V →ₗ[k] S k P} (hf : Compatible ρ D c f)
    (B : Matrix (Fin 2) (Fin 2) P) (h : B.IsSymm) (v : V) (x : Fin 2 → P) :
    (f (ρ (complement P (upper B h)) v)).val x =
      (ψ (c.val * (x ⬝ᵥ B *ᵥ x)) : k) * (f v).val x := by
  obtain ⟨u,hu⟩ := (coordinates P).surjective x
  rw [← show free u = x from hu,← pad_phase,lift_upper]
  let l : V →ₗ[k] k := (LinearMap.proj u).comp ((Schwartz.evaluate (coordinates P)).comp f)
  have ne : u.val 0 ≠ 0 := by rw [u.property]; exact one_ne_zero
  apply row_functional D.add ρ D.nt R.per R.low c.ne_zero ne l _ (pad B) (pad_symm h) v
  intro j t y
  obtain ⟨w,r,e,fix⟩ := modulations j t
  have eq : element w r = upper (Shear.row 0 j t) (Shear.row_symmetric _ _ _) := by
    rw [element,translation,fix,slide_self,map_one,mul_one]
    exact Subtype.ext (congrArg (fun C : Mat P => fromBlocks 1 C 0 1) e)
  have resp : f (ρ (element w r) y) = schrodinger D.lc c.val w r (f y) := hf (w,r) y
  change (f (ρ (upper _ _) y)).val (free u) = _ * (f y).val (free u)
  rw [← eq,resp,← e,phase_trace,on_slice,fix]

end
end ACSP.Sp.Jacobi
