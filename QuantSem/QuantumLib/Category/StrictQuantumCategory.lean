/-
Copyright (c) 2026 William Hasley. All rights reserved.
Released under GNU GPL3 license as described in the file LICENSE.
Authors: William Hasley
-/

module

public import Mathlib.CategoryTheory.Monoidal.Category

namespace StrictQuantumCategoryTheory

open CategoryTheory

public class StrictQuantumCategory (C : Type u) [𝒞 : Category.{v, u} C] extends MonoidalCategory C


end StrictQuantumCategoryTheory
