/- §4 Glueing Programs Together

In functional programming languages, a complete functional
program is just a function. In the same way we could glue
functions together in §3, we can glue the programs together.

for f, g programs we can make a new program

(g · f) 

which evaluated looks like g (f input)

This is nothing special, it can be done in conventional
programming languages as well. This would be achieved
by storing the output of (f input) in a tmp file and feeding
it into g.

Argument is made that this could be a bit shitty, what if output
is too big. I guess this makes sense. But I don't immediately
think of this as super consequential. I'll play along...

Functional languages solve this by running f and g together
in "strict synchronisation". f starts when g attempts to read
input, and only runs for long enough to deliver output
that g is trying to read. Then f is suspended and g runs
until it tries to read more input. 

Added bonus, if g terminates before finishing reading f's
output then f is aborted. f can even be non-terminating with
infinite output.

> "This allows termination conditions to be separated from loop bodies"

Sounds cool, not really sure what it means. We shall see, I guess.

Since this way of evaluating runs f as little as possible, it is
called "lazy evaluation".

We get the benefit of 

> "modularising a program as a generator
> which constructs a large number of possible answers, and a 
> selector which chooses the appropriate one."

Apparently this is the most powerful benefit of FP. I am 
yet to believe that until I see examples to help me understand.
-/
