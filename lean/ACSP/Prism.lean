import ACSP.CompactIntegral
import Mathlib.Tactic.LinearCombination

/-!
# The prism homotopy on homogeneous cochains

Represent a cochain of degree n by a function on lists, zero outside
length n+1. The differential is the alternating sum over deletions.
The prism inserts a repeated vertex and translates the vertices
from that vertex onward. No division occurs in this identity.
-/
namespace ACSP.Wild
variable {W k : Type*} [Field k]

def front (a : W) (f : List W → k) : List W → k := fun xs => f (a :: xs)

def d (f : List W → k) : List W → k
  | [] => 0
  | x :: xs => f xs - d (front x f) xs

theorem d_sub (f g : List W → k) (xs : List W) :
    d (f - g) xs = d f xs - d g xs := by
  induction xs generalizing f g with
  | nil => simp [d]
  | cons a xs ih =>
    change f xs - g xs - d (front a f - front a g) xs =
      (f xs - d (front a f) xs) - (g xs - d (front a g) xs)
    rw [ih]
    abel

theorem d_map (u : W → W) (f : List W → k) (xs : List W) :
    d (f ∘ List.map u) xs = d f (xs.map u) := by
  induction xs generalizing f with
  | nil => rfl
  | cons a xs ih =>
    change f (xs.map u) - d (front (u a) f ∘ List.map u) xs =
      f (xs.map u) - d (front (u a) f) (xs.map u)
    rw [ih]

def prism (u : W → W) (f : List W → k) : List W → k
  | [] => 0
  | x :: xs => f (x :: u x :: xs.map u) - prism u (front x f) xs

theorem prism_sub (u : W → W) (f g : List W → k) (xs : List W) :
    prism u (f - g) xs = prism u f xs - prism u g xs := by
  induction xs generalizing f g with
  | nil => simp [prism]
  | cons a xs ih =>
    rw [prism,prism,prism]
    change _ - prism u (front a f - front a g) xs = _
    rw [ih,Pi.sub_apply]
    abel

theorem prism_identity (u : W → W) (f : List W → k) (xs : List W) :
    d (prism u f) xs + prism u (d f) xs = f (xs.map u) - f xs := by
  induction xs generalizing f with
  | nil => simp [d,prism]
  | cons a xs ih =>
    have hf : front a (prism u f) = front (u a) (front a f) ∘ List.map u -
        prism u (front a f) := rfl
    have hd : front a (d f) = f - d (front a f) := rfl
    rw [d,prism,hf,hd,d_sub,d_map,prism_sub,d,d,List.map_cons]
    have e := ih (front a f)
    unfold front at e ⊢
    linear_combination e

end ACSP.Wild
