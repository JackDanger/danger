use danger_rt::native::Mailboxes;
use std::collections::VecDeque;
use std::sync::Arc;
use std::time::Duration;

#[test]
fn arrivals_cannot_overtake_a_prefix_or_change_its_senders() {
    let boxes = Mailboxes::new(3);
    let mut prefix = VecDeque::new();
    boxes.send_fifo(0, 1, 10);
    boxes.send_fifo(0, 2, 20);
    boxes.send_fifo(0, 1, 30);
    assert_eq!(boxes.receive_fifo(0, &mut prefix), (1, 10));
    assert_eq!(prefix.len(), 2);
    boxes.send(0, 2, 40);
    boxes.send_fifo(0, 1, 50);
    for item in [(2, 20), (1, 30), (2, 40), (1, 50)] {
        assert_eq!(boxes.receive_fifo(0, &mut prefix), item);
    }
}

#[test]
fn repeated_empty_transitions_and_concurrent_publishers() {
    let boxes = Arc::new(Mailboxes::new(3));
    let (done, result) = std::sync::mpsc::channel();
    let reader = Arc::clone(&boxes);
    let worker = std::thread::spawn(move || {
        let mut next = [0; 3];
        let mut prefix = VecDeque::new();
        for _ in 0..20_000 {
            let (from, value) = reader.receive_fifo(0, &mut prefix);
            assert_eq!(value, next[from]);
            next[from] += 1;
        }
        done.send(next).unwrap();
    });
    std::thread::scope(|scope| {
        for id in 1..=2 {
            let boxes = &boxes;
            scope.spawn(move || {
                for i in 0..10_000 {
                    boxes.send_fifo(0, id, i);
                    if i % 100 == 0 {
                        std::thread::yield_now();
                    }
                }
            });
        }
    });
    assert_eq!(
        result.recv_timeout(Duration::from_secs(10)).unwrap(),
        [0, 10_000, 10_000]
    );
    worker.join().unwrap();
}

#[test]
fn stream_preserves_senders_across_static_and_dynamic_routes() {
    let boxes = danger_rt::native::Streams::new(3);
    boxes.send(0, 2, 7);
    let reader = boxes.reader(0);
    boxes.send_fifo(0, 1, 8);
    assert_eq!(boxes.receive_fifo(0, reader), (2, 7));
    assert_eq!(boxes.receive_fifo(0, reader), (1, 8));
}

#[test]
fn bulk_append_keeps_the_prefix_and_partial_tail() {
    let boxes = Mailboxes::new(3);
    let mut prefix = VecDeque::new();
    boxes.send_fifo(0, 2, 99);
    boxes.send_batch(0, 1, 0..0);
    boxes.send_batch(0, 1, 0..513);
    assert_eq!(boxes.receive_fifo(0, &mut prefix), (2, 99));
    for i in 0..513 {
        assert_eq!(boxes.receive_fifo(0, &mut prefix), (1, i));
    }
}
