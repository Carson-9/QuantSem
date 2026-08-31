/-
Copyright (c) 2026 William Hasley. All rights reserved.
Released under GNU GPL3 license as described in the file LICENSE.
Authors: William Hasley
-/


module

public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

namespace QuantumCategoryTheory

open CategoryTheory

public class DaggerCategory (C : Type u) [𝒞 : Category.{v, u} C] where
  dagger {X Y : C} (f : X ⟶ Y) : Y ⟶ X
  dagger_inv {X Y : C} (f : X ⟶ Y) : dagger (dagger f) = f
  dagger_id {X : C} : dagger (CategoryStruct.id X) = CategoryStruct.id X
  dagger_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    dagger (f ≫ g) = (dagger g) ≫ (dagger f)

scoped postfix:100 "†" => DaggerCategory.dagger

public def isUnitary {C : Type u} [𝒞 : Category.{v, u} C] [DaggerCategory C]
  {X Y : C} (f : X ⟶ Y) [IsIso f] : Prop := f† = CategoryTheory.inv f

public class SuperpositionCategory (C : Type u) [𝒞 : Category.{v, u} C] where
  add {X Y : C} (f g : X ⟶ Y) : X ⟶ Y
  add_comm {X Y : C} (f g : X ⟶ Y) : add f g = add g f
  add_assoc {X Y : C} (f g h : X ⟶ Y) : add (add f g) h = add f (add g h)
  add_unit (X Y : C) : X ⟶ Y
  add_unit_isunit {X Y : C} (f : X ⟶ Y) : add f (add_unit X Y) = f
  add_left_comp {X Y Z: C} (f : X ⟶ Y) (g g' : Y ⟶ Z) : f ≫ (add g g') = add (f ≫ g) (f ≫ g')
  add_right_comp {X Y Z: C} (f f' : X ⟶ Y) (g : Y ⟶ Z) : (add f f') ≫ g = add (f ≫ g) (f' ≫ g)
  comp_unit_left {X Y : C} (f : X ⟶ Y) : (add_unit X X) ≫ f = add_unit X Y
  comp_unit_right {X Y : C} (f : X ⟶ Y) : f ≫ (add_unit Y Y) = add_unit X Y

public class QuantumCategory (C : Type u) [𝒞 : Category.{v, u} C]
  extends MonoidalCategory C, DaggerCategory C, SuperpositionCategory C
  -- Need zero objects, zero morphisms, biproducts ...
  -- TODO

scoped infixr:90 " + " => SuperpositionCategory.add

public abbrev Scalars (C : Type u) [𝒞 : Category.{v, u} C] [QuantumCategory C] : Type v
  := (MonoidalCategoryStruct.tensorUnit C) ⟶ (MonoidalCategoryStruct.tensorUnit C)

public abbrev smul {C : Type u} [𝒞 : Category.{v, u} C] [QuantumCategory C]
  {X Y : C} (s : Scalars C) (f : X ⟶ Y) : X ⟶ Y
  :=  (MonoidalCategoryStruct.leftUnitor X).inv   ≫
      (MonoidalCategoryStruct.tensorHom s f)      ≫
      (MonoidalCategoryStruct.leftUnitor Y).hom

scoped infixr:100 " • " => smul


end QuantumCategoryTheory
