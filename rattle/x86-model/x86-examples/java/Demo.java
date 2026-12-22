// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
import java.lang.ref.WeakReference;
import java.util.concurrent.atomic.AtomicLong;

public class Demo extends Thread {
    interface Tree { int size(); }

    record Leaf() implements Tree {
        public int size() { return 1; }
    }

    record Node(Tree left, Tree right) implements Tree {
        public int size() { return 1 + left.size() + right.size(); }
    }

    record Stump() implements Tree {
        public int size() { return 0; }
    }

    static Tree grow(int depth) {
        return depth == 0 ? new Leaf() : new Node(grow(depth - 1), grow(depth - 1));
    }

    static int depth(int n) { return depth(n + 1) + 1; }

    static final AtomicLong nodes = new AtomicLong();
    static int trees;

    public void run() {
        for (int i = 0; i < 30; i++) {
            nodes.addAndGet(grow(10).size());
            synchronized (Demo.class) { trees++; }
        }
    }

    public static void main(String[] args) throws InterruptedException {
        var garbage = new WeakReference<>(grow(3));
        Demo[] threads = {new Demo(), new Demo(), new Demo(), new Demo()};
        for (var thread : threads) thread.start();
        for (var thread : threads) thread.join();
        System.out.println("trees: " + trees + ", nodes: " + nodes);
        System.out.println("collected: " + garbage.refersTo(null));
        System.out.println("a class the compiler had not seen: " + new Node(new Stump(), grow(2)).size());
        try { new Node(null, null).size(); } catch (NullPointerException e) { System.out.println(e); }
        try { depth(0); } catch (StackOverflowError e) { System.out.println(e); }
    }
}
