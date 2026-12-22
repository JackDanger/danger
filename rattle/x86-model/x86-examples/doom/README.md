# Doom

Ubuntu's Chocolate Doom plays the first two seconds of a recorded Freedoom game, in which the player walks forward and shoots a zombie.

    ./run.sh

The terminal shows each frame as the game draws it. At the end, `work/out` holds the 70 frames at 320 by 200, `play.html` plays them in a browser, and their hash is compared with `expected`, which comes from a native run.

The run takes 250 million steps, about 15 minutes: two to start, then 11 seconds a frame. It covers the dynamic loader with 49 libraries, a second thread, the game's fixed-point renderer and rules, and SDL's software blitters.

SDL writes frames to files in place of a window, and there is no sound. Not on the model: copying the start of the game's recording, and drawing in the terminal.
