/-
Copyright (c) 2026 William Hasley. All rights reserved.
Released under GNU GPL3 license as described in the file LICENSE.
Authors: William Hasley
-/

module

public import Mathlib.CategoryTheory.Monoidal.Category

namespace QuantumCategory

open CategoryTheory

class DaggerCategory (C : Type u) [𝒞 : Category.{v, u} C] where
  dagger {X Y : C} (f : X ⟶ Y) : Y ⟶ X
  dagger_inv {X Y : C} (f : X ⟶ Y) : dagger (dagger f) = f
  dagger_id {X : C} : dagger (CategoryStruct.id X) = CategoryStruct.id X
  dagger_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    dagger (CategoryStruct.comp f g) = CategoryStruct.comp (dagger g) (dagger f)

class StrictQuantumCategory (C : Type u) [𝒞 : Category.{v, u} C] extends MonoidalCategory C, DaggerCategory C

end QuantumCategory
