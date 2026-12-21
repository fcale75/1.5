import ACSP.LineDetection

/-!
# Restriction to a rescaled unipotent orbit

If the character of a restriction along n(cr) is ψ(rl), the
corresponding character before rescaling has parameter l/c.
-/
namespace ACSP.Balls
open Sp.Line ClassSet Multiplicative Frequency
noncomputable section
variable {P k T : Type} [Field P] [Field k] [Group T] {i : SL P →* T}
    {ψ : P → kˣ} {O : Subring P} {z : T → k}

def sample (i : SL P →* T) (t : T) (c : P) : (T → k) →ₗ[k] Multiplicative P → k where
  toFun y r := y (t * i (n (c*r.toAdd)))
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem n_add (r s : P) : n (r+s) = n r * n s :=
  map_mul (unipotent P) (ofAdd r) (ofAdd s)

theorem sample_shift (t : T) (c r : P) (g : SL P) :
    sample i t c (right k (i (n (c*r)*g)) z) =
      shifts P k (ofAdd r) (sample i t c (right k (i g) z)) := by
  funext s
  change z (t * i (n (c*s.toAdd)) * i (n (c*r)*g)) =
    z (t * i (n (c*(s.toAdd+r))) * i g)
  rw [mul_add,n_add,map_mul,map_mul]
  simp only [mul_assoc]

variable [TopologicalSpace P] {l c : P} {t : T}
    {L : (Multiplicative P → k) →ₗ[k] k}

theorem EvenSpectrum.rescale (spec : EvenSpectrum i ψ O z) (test : Test ψ l L)
    (nc : c ≠ 0)
    (sm : ∀ g, sample i t c (right k (i g) z) ∈ smoothPart (shifts P k))
    {h : SL P} (nz : L (sample i t c (right k (i h) z)) ≠ 0) : EvenVal O (l/c) := by
  refine spec (L.comp (sample i t c)) _ ?_ h nz
  intro r g
  have eq := test (r/c) _ (sm g)
  rw [← sample_shift,mul_div_cancel₀ _ nc,show r/c*l = r*(l/c) by ring] at eq
  exact eq

variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    {e : T →* A} {Γ U : Subgroup A} {x : A → k}

def along (j : SL P →* A) (a h : A) (x : A → k) (s : Multiplicative P) : k :=
  x (a * j (n s.toAdd) * h)

theorem along_smooth (ex : Extends e Γ U z x) (op : IsOpen (U : Set A))
    (cont : Continuous (fun r : P => e (i (n r)))) (a h : A) :
    along (e.comp i) a h x ∈ smoothPart (shifts P k) := by
  let j := e.comp i
  have ct : Continuous (fun r : Multiplicative P => j (n r.toAdd) * h) :=
    (cont.comp continuous_toAdd).mul continuous_const
  change IsLocallyConstant (fun r => shifts P k r (along j a h x))
  rw [IsLocallyConstant.iff_eventually_eq]
  intro r
  have ct' := continuous_const (y := (j (n r.toAdd)*h)⁻¹) |>.mul ct
  filter_upwards [(ct'.tendsto r).eventually
    (op.eventually_mem (show (j (n r.toAdd)*h)⁻¹ * (j (n r.toAdd)*h) ∈ (U : Set A)
      by simp))] with s hs
  funext u
  change x (a * j (n (u.toAdd+s.toAdd)) * h) = x (a * j (n (u.toAdd+r.toAdd)) * h)
  rw [n_add,n_add,map_mul,map_mul]
  simpa [mul_assoc] using ex.invariant Γ.one_mem hs (a * j (n u.toAdd) * (j (n r.toAdd)*h))

theorem sample_smooth [IsTopologicalRing P] (ex : Extends e Γ U z x) (op : IsOpen (U : Set A))
    (cont : Continuous (fun r : P => e (i (n r)))) (t : T) (c : P) (g : SL P) :
    sample i t c (right k (i g) z) ∈ smoothPart (shifts P k) := by
  let j := e.comp i
  let f := fun r : Multiplicative P => ofAdd (c*r.toAdd)
  have cf : Continuous f := continuous_ofAdd.comp (continuous_const.mul continuous_toAdd)
  let y := along j (e t) (j g) x
  have lc : IsLocallyConstant (fun r => shifts P k r y) := along_smooth ex op cont _ _
  have eq : (fun r => shifts P k r (sample i t c (right k (i g) z))) =
      (fun v => v ∘ f) ∘ ((fun r => shifts P k r y) ∘ f) := by
    funext r s
    change z (t * i (n (c*(s.toAdd+r.toAdd))) * i g) =
      x (e t * e (i (n (c*s.toAdd+c*r.toAdd))) * e (i g))
    rw [mul_add,← map_mul,← map_mul,ex.restrict]
  change IsLocallyConstant (fun r => shifts P k r (sample i t c (right k (i g) z)))
  rw [eq]
  exact (lc.comp_continuous cf).comp _

end
end ACSP.Balls
