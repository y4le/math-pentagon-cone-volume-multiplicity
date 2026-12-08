# How many pentagons share the same slices?

Yale Thomas

This is a companion to *[Pentagons with the same cone-volume measure: five for regular normals,
seven for rational normals](pentagon-cone-volume-multiplicity.md)*
([PDF](pentagon-cone-volume-multiplicity.pdf)). It explains the results in plain language.

> **Author and AI disclosure.** Yale Thomas is an amateur, not a trained mathematician. This
> work was developed with heavy AI assistance from the Gemini, Claude and Codex model families,
> covering conjectures, proofs, Lean 4 checks, calculations, review and writing. It has not
> been peer-reviewed by human mathematicians. The author is responsible for the results and
> text.

## The puzzle

Build a yard with five straight fences. Each fence faces a fixed compass direction, the same five
directions every time, but you may slide each fence in or out. Drive a stake somewhere inside the
yard and run a string from the stake to every corner. The strings cut the yard into five
pizza-slice triangles, one against each fence.

Now someone tells you only the five slice areas, say 7, 4, 1, 1 and 4, in order around the yard.
Can you rebuild the yard? Or could several differently shaped yards, with the same five fence
directions, produce exactly the same five areas?

Mathematicians call this the discrete logarithmic Minkowski problem, and the slice areas are
called cone volumes. It belongs to a large family of questions that ask how much of a shape's
geometry a list of measurements pins down. When the fence directions come in opposite pairs and
the yard is centrally symmetric, no other centrally symmetric yard gives the same areas, except in
degenerate cases like the rectangles below. Without symmetry the answer can be more than one,
and how many is an active research question. In October 2026 Baumbach, Chen and Henk gave an
example of three different yards with evenly spaced fences and the same five slice areas.

## Fewer fences: triangles and squares

With three fences in evenly spaced directions, the yard is an equilateral triangle, so all three
fences have the same length. Each slice area is therefore proportional to its fence's distance from
the stake, and the total area fixes the overall scale, leaving exactly one yard.

With four fences facing north, east, south and west, the yard is a rectangle. Opposite slices
together always make half the rectangle, so the two north–south slices must add up to the same
total as the two east–west slices. If they don't, no rectangle works. If they do, infinitely many
do: stretching the yard in one direction and squeezing it by the same factor in the perpendicular
direction around the fixed stake preserves every individual slice area without moving the stake.
Four fences in less special directions give at most three yards, a result of Liu, Lu, Sun and
Xiong.

## Five evenly spaced fences: usually one, three or five

![The five yards with evenly spaced fence directions and slice areas 7, 4, 1, 1 and 4, drawn at the same scale. The dot is the stake. The middle yard is mirror-symmetric; the other four come in mirror-image pairs.](figures/fig1_five_pentagons.svg)

Point the five fences in evenly spaced directions, like the sides of a regular pentagon, and ask
for areas that are mirror-symmetric, in the pattern $a, b, c, c, b$. The paper proves two facts.

First, there are never more than five yards. The proof turns the problem into two ordinary
equations in one unknown, a ratio of two fence distances. A cubic equation produces the
mirror-symmetric yards, and a quartic equation produces yards in mirror-image pairs. A short
argument about the signs of the coefficients shows that the cubic and quartic can't both
contribute their maximum at once, which leaves at most 1 + 2 + 2 = 5. The bound holds for every
choice of $a$, $b$ and $c$, including the borderline cases where two yards are about to merge.

Second, the areas 7, 4, 1, 1, 4 give exactly five yards (figure above). Each yard is a clean,
isolated solution: nudge the areas a little and each yard moves a little, without splitting or
vanishing. Among mirror-symmetric targets $(a, b, c, c, b)$, these areas are also the smallest
whole numbers that give five yards, both by total area (17) and by the largest slice (7).

![Number of yards for evenly spaced fences and areas $a, b, c, c, b$, measured in units where $c = 1$. Blue regions give three yards, the thin orange wedge gives five, and everything else off the boundary curves gives one. The dots mark the areas 4, 4, 1, 1, 4 of Baumbach, Chen and Henk and the areas 7, 4, 1, 1, 4 of this paper.](figures/fig2_phase_diagram.svg)

The second figure is a map of the answer as $a$ and $b$ vary. Most of the map gives one yard. The
blue regions give three. Five appears only in the orange wedge starting near $a = 5.66$,
$b = 3.55$. In the plotted range it is thin (at $b = 4$ it spans only $a$ from about 6.94 to 7.10,
width 0.155), which is why the earlier example with $a = 4$ found three yards and $a = 7$ finds
five; farther out, the wedge widens quadratically with $b$ (width about 19.7 at $b = 10$ and 3,812
at $b = 100$). On the boundary curves themselves, where yards merge, other counts such as two can
occur.

Without the mirror pattern, a computer followed every possible solution for 8,000 different area
lists and never found more than five yards. Whether five is the true limit for evenly spaced
fences is still an open question.

## Tilting the fences: seven

The fences need not be evenly spaced. With five carefully chosen directions, whose angles are
about 0°, 1°, 67°, 187° and 232°, and slice areas 9, 140, 88708, 11122 and 21, there are seven
different yards. The extreme areas make them long, thin slivers, so we list them in a table in the
paper instead of drawing them. A computer proof finds each yard inside a tiny box, shows the box
holds exactly one, and checks that the seven boxes don't overlap.

## Never more than eleven

Finally, the paper proves that five fences in any directions, as long as no two are parallel,
never give more than eleven yards for any areas. The argument counts solutions with complex
numbers allowed. For directions that can enclose a yard at all, negating every fence distance $h$ to $-h$ leaves
the quadratic slice-area equations unchanged, even though only positive distances enclose a yard
around the stake. Solutions therefore come in opposite-sign pairs, and there are always exactly
eleven such pairs counted with multiplicity: when two pairs merge, the merged pair counts twice,
so fewer than eleven distinct pairs can occur. Real yards are among these pairs. For the seven-yard example the other four
pairs are not yards, so seven is the full count. The true maximum for five fences lies somewhere
from seven to eleven.

## What is checked by computer

The Lean 4 proof assistant checks the bound of five, the five yards for 7, 4, 1, 1, 4, the
smallest-whole-number claim, the triangle and square facts, and the seven yards. The limit of
eleven, the map in the second figure and the 8,000-case search are ordinary mathematics and
computation, not yet checked by Lean.
