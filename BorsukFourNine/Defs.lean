/-
Copyright 2026 The Formal Conjectures Authors.
Modifications Copyright 2026 Eonwoo Yoo.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

scoped[EuclideanGeometry] notation "ℝ^" n:65 => EuclideanSpace ℝ (Fin n)

open Metric Bornology
open scoped EuclideanGeometry

namespace Borsuk

variable {E : Type*} [PseudoEMetricSpace E]

/--
`HasBorsukCover k s` means that the set `s` can be covered by `k` sets, each of strictly
smaller extended diameter than `s`.
-/
def HasBorsukCover (k : ℕ) (s : Set E) : Prop :=
  ∃ c : Fin k → Set E, s ⊆ ⋃ i, c i ∧ ∀ i, ediam (c i) < ediam s

/-- An isometry preserves the existence of a cover by a fixed number of sets of
strictly smaller diameter. -/
theorem HasBorsukCover.isometry_image_iff
    {E F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    {f : E → F} (hf : Isometry f) {k : ℕ} {s : Set E} :
    HasBorsukCover k (f '' s) ↔ HasBorsukCover k s := by
  constructor
  · rintro ⟨c, hcover, hsmall⟩
    refine ⟨fun i => f ⁻¹' c i, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover ⟨x, hx, rfl⟩)
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    · intro i
      calc ediam (f ⁻¹' c i)
          = ediam (f '' (f ⁻¹' c i)) := (hf.ediam_image _).symm
        _ ≤ ediam (c i) := ediam_mono (Set.image_preimage_subset _ _)
        _ < ediam (f '' s) := hsmall i
        _ = ediam s := hf.ediam_image s
  · rintro ⟨c, hcover, hsmall⟩
    refine ⟨fun i => f '' c i, ?_, fun i => ?_⟩
    · rintro y ⟨x, hx, rfl⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hx)
      exact Set.mem_iUnion.mpr ⟨i, x, hi, rfl⟩
    · rw [hf.ediam_image, hf.ediam_image]
      exact hsmall i

end Borsuk
