import ACSP.TernaryEverywhere

/-! # Approximating finitely many local binary values up to squares -/
namespace ACSP.QuadraticForms
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum SquareClasses FiniteIdeles Filter Hecke
open scoped NumberField.AdeleRing Classical
variable {F : Type} [Field F] [NumberField F] {d : F}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]ˣ
local notation "K" v:max => HeightOneSpectrum.adicCompletion F v
local notation "ιv" v:max => algebraMap F (HeightOneSpectrum.adicCompletion F v)
variable {S : Set (HeightOneSpectrum (𝓞 F))} {q : HeightOneSpectrum (𝓞 F)}

attribute [local instance] Hermitian.PrimeTopology.charZero

attribute [local instance] Hermitian.PrimeTopology.field
open Topology

theorem shift_positive (u b : ℝ) (hu : 0 < u) :
    0 < (u+(1+b^2))^2+b := by
  nlinarith [sq_nonneg (b+1/2),sq_nonneg (u+b^2)]

theorem approximate_values (fin : S.Finite) (b : F)
    (x y : ∀ i : S, K i.val)
    (nz : ∀ i : S, x i ^ 2 + (ιv i.val) b * y i ^ 2 ≠ 0) :
    ∃ d : F, d ≠ 0 ∧ Positive d ∧ Two 1 b d ∧ ∀ i : S, ∃ r : K i.val,
      (ιv i.val) d = (x i ^ 2 + (ιv i.val) b * y i ^ 2) * r^2 := by
  by_cases empty : IsEmpty S
  · exact ⟨1,one_ne_zero,fun σ => by simp,⟨1,0,by simp⟩,fun i => isEmptyElim i⟩
  obtain ⟨i₀⟩ := not_isEmpty_iff.mp empty
  have := fin.to_subtype
  let P := ∀ i : S, K i.val
  let p : P × P := (fun i => x i - (1+((ιv i.val) b * y i^2)^2),y)
  let f := fun (i : S) (z : P × P) =>
    (z.1 i + (1+((ιv i.val) b * z.2 i ^ 2)^2))^2 + (ιv i.val) b * z.2 i ^ 2
  have near : ∀ᶠ z in 𝓝 p, ∀ i : S, ∃ u : K i.val, u ≠ 0 ∧
      f i z = (x i ^ 2 + (ιv i.val) b * y i ^ 2) * u^2 := by
    apply eventually_all.mpr
    intro i
    have ct : Continuous (f i) := by
      unfold f
      have a : Continuous (fun z : P × P => z.1 i) := (continuous_apply i).comp continuous_fst
      have c : Continuous (fun z : P × P => z.2 i) := (continuous_apply i).comp continuous_snd
      exact (a.add (continuous_const.add ((continuous_const.mul (c.pow 2)).pow 2))).pow 2
        |>.add (continuous_const.mul (c.pow 2))
    have lim := ct.tendsto p
    rw [show f i p = _ from (by simp [f,p] : f i p = x i^2 + (ιv i.val) b * y i^2)] at lim
    exact lim.eventually (LocalPower.square_near (nz i))
  obtain ⟨U,hU,op,hp⟩ := mem_nhds_iff.mp near
  obtain ⟨⟨u,v⟩,h⟩ := ((dense_positive fin).prodMap (dense_positive fin)).exists_mem_open op ⟨p,hp⟩
  let a := u.val.val + (1+(b*v.val.val^2)^2)
  let d := a^2+b*v.val.val^2
  have eq (i : S) : ∃ r : K i.val, r ≠ 0 ∧
      (ιv i.val) d = (x i ^ 2 + (ιv i.val) b * y i ^ 2) * r^2 := by
    simpa only [d,a,map_add,map_pow,map_one,map_mul,f,Prod.map] using hU h i
  refine ⟨d,?_,?_,⟨a,v.val.val,by rw [one_mul]⟩,fun i => (eq i).imp fun _ h' => h'.2⟩
  · obtain ⟨r,nr,e⟩ := eq i₀
    exact fun h' => mul_ne_zero (nz i₀) (pow_ne_zero _ nr) (e.symm.trans (by rw [h',map_zero]))
  intro σ
  simp only [d,a,map_add,map_pow,map_one,map_mul]
  exact shift_positive _ _ (u.property σ)

end
end ACSP.QuadraticForms
